import NonlinearEW.SharpSecondThin

/-!
# Finite support and spatially symmetric bounds for the thin witness
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)
namespace Thin

variable {d r : ℝ}

open scoped Classical

def w (α a r : ℝ) (z : Z) :=
  if (z.1,z.2.1) ∈ region D r then mark α a (level α) z.2.2 else 0

lemma w_meas (α a r : ℝ) : Measurable (w D α a r) :=
  Measurable.ite ((measurable_fst.prodMk measurable_snd.fst) (region_meas D r))
    ((mark_meas α a (level α)).comp measurable_snd.snd) measurable_const

lemma w_nn (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (r : ℝ) (z : Z) :
    0 ≤ w D α a r z := by
  unfold w
  split
  · exact mark_nn hα h₂ ha _ _
  · exact le_rfl

lemma w_le (hα : 1 < α) (h₂ : α < 2) (a r : ℝ) (z : Z) :
    w D α a r z ≤ gap α := by
  unfold w
  split
  · exact (mark_le hα h₂ (ceiling_pos α).le (le_refl (level α)) a z.2.2).trans
      (ceiling_le_gap h₂)
  · exact (gap_pos α).le

lemma mark_eq {x : ℝ} (hb : level α ≤ b) (hx : x ≤ level α) :
    mark α a b x = mark α a (level α) x := by
  simp [mark,indicator,mem_Ioc,hx,hx.trans hb]

lemma L_cut (α β a b d r : ℝ) (z y : Z) :
    L D α β a b d r z y = 0 ∨ L D α β a b d r z y = K D α β a b z y := by
  unfold L
  split <;> simp

lemma L_mask {z y : Z} (h : L D α β a b d r z y ≠ 0) :
    mask D α d r z y := by
  by_contra hm
  exact h (ite_eq_right hm)

lemma L_eq {z y : Z} (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 ≤ a) (hd : 0 < d) (hm : mask D α d r z y) :
    L D α β a b d r z y =
      D.phi (z.1,z.2.1) * mark α a b z.2.2 *
        (fluctScale α β * mark α a b y.2.2 * (heat (z.1-y.1) z.2.1 y.2.1).toReal) := by
  have ht : 0 < y.1 ∧ y.1 < z.1 := times D hd hm.1 hm.2.1
  simp only [L,ite_eq_left hm,K,q,Stein.product,link,ht,and_self,ite_true,ENNReal.toReal_mul,
    mark_weight hα h₂ hβ ha]

lemma w_eq {z y : Z} (hd : 0 < d) (hb : level α ≤ b) (hm : mask D α d r z y) :
    w D α a r z = mark α a b z.2.2 ∧ w D α a r y = mark α a b y.2.2 := by
  obtain ⟨hz,hy⟩ := locations D hd hm.1 hm.2.1
  unfold w
  rw [ite_eq_left hz,ite_eq_left hy,mark_eq hb hm.2.2.1,mark_eq hb hm.2.2.2]
  exact ⟨rfl,rfl⟩

lemma L_support {z y : Z} (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 ≤ a) (hd : 0 < d) (h : L D α β a b d r z y ≠ 0) :
    z ∈ atomSet D a r ∧ y ∈ atomSet D a r := by
  have hm := L_mask D h
  obtain ⟨hz,hy⟩ := locations D hd hm.1 hm.2.1
  rw [L_eq D hα h₂ hβ ha hd hm] at h
  refine ⟨⟨hz,?_⟩,⟨hy,?_⟩⟩ <;> by_contra hc
  · have ho : z.2.2 ∉ Ioc a b := fun hm => hc hm.1
    simp [mark,ho] at h
  · have ho : y.2.2 ∉ Ioc a b := fun hm => hc hm.1
    simp [mark,ho] at h



lemma L_bound (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a)
    (hd : 0 < d) (hb : level α ≤ b) (z y : Z) :
    |L D α β a b d r z y| ≤ D.bound * fluctScale α β * w D α a r z ∧
      |L D α β a b d r z y| ≤ D.bound * fluctScale α β * w D α a r y := by
  have hs := fluctScale_pos hα h₂ hβ
  have hD := bound_nn D
  have hZ := w_nn D hα h₂ ha r z
  have hY := w_nn D hα h₂ ha r y
  by_cases h : L D α β a b d r z y = 0
  · rw [h,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hm := L_mask D h
  have ht : gap α ≤ z.1 - y.1 := hm.2.1.1.1
  have ht' := (gap_pos α).trans_le ht
  let k := (heat (z.1-y.1) z.2.1 y.2.1).toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hu : k ≤ (z.1-y.1)⁻¹ := by
    have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (Positive.planar_heat_le ht' z.2.1 y.2.1)
    rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr ht'.le)] at hw
  have hp : ∀ x : Z, w D α a r x * k ≤ 1 := by
    intro x
    exact (mul_le_mul ((w_le D hα h₂ a r x).trans ht) hu hk ht'.le).trans_eq
      (mul_inv_cancel₀ ht'.ne')
  obtain ⟨hz,hy⟩ := w_eq D (a:=a) hd hb hm
  rw [L_eq D hα h₂ hβ ha hd hm,←hz,←hy,abs_mul,abs_mul,abs_of_nonneg hZ,
    abs_of_nonneg (show 0 ≤ fluctScale α β * w D α a r y * k by positivity)]
  have hu' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (phi_bound D (z.1,z.2.1)) hZ)
    (show 0 ≤ fluctScale α β * w D α a r y * k by positivity)
  constructor
  · refine hu'.trans ?_
    rw [show D.bound * w D α a r z * (fluctScale α β * w D α a r y * k) =
        D.bound * fluctScale α β * w D α a r z * (w D α a r y * k) by ring]
    exact mul_le_of_le_one_right (by positivity) (hp y)
  · refine hu'.trans ?_
    rw [show D.bound * w D α a r z * (fluctScale α β * w D α a r y * k) =
        D.bound * fluctScale α β * w D α a r y * (w D α a r z * k) by ring]
    exact mul_le_of_le_one_right (by positivity) (hp z)

lemma box (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a)
    (hd : 0 < d) (hb : level α ≤ b) (r : ℝ) :
    Box α (L D α β a b d r) (atomSet D a r) (D.bound * fluctScale α β) := by
  refine ⟨L_meas D ..,atomSet_meas D ..,atomSet_finite D hα ha r,?_,?_⟩
  · intro z y
    exact (L_bound D (r:=r) hα h₂ hβ ha.le hd hb z y).1.trans
      (mul_le_of_le_one_right (mul_nonneg (bound_nn D) (fluctScale_pos hα h₂ hβ).le)
        ((w_le D hα h₂ a r z).trans (gap_le_one h₂)))
  · intro z y h
    by_contra h'
    have hv := L_support D hα h₂ hβ ha.le hd h'
    exact h.elim (fun e => e hv.1) (fun e => e hv.2)


end Thin

end NonlinearEW.Sharp
