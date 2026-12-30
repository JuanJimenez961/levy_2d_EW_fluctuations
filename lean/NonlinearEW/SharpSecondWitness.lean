import NonlinearEW.SharpSecondProduct
import NonlinearEW.PositiveDoubleFourth

/-!
# Finite-intensity witnesses and the four moments needed for duality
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

/-- A bounded two-point kernel on a box of finite intensity. Each of
these conditions is imposed only at a fixed positive lower cutoff. -/
structure Box (α : ℝ) (L : Z → Z → ℝ) (A : Set Z) (C : ℝ) : Prop where
  meas : Measurable (uncurry L)
  set : MeasurableSet A
  finite : intensity 2 α A ≠ ∞
  bounded : ∀ z y, |L z y| ≤ C
  vanish : ∀ z y, z ∉ A ∨ y ∉ A → L z y = 0

variable {L : Z → Z → ℝ} {A : Set Z}

namespace Box
variable (h : Box α L A C)
include h

lemma flip : Box α (fun z y => L y z) A C :=
  ⟨h.meas.comp measurable_swap,h.set,h.finite,fun z y => h.bounded y z,
    fun z y hzy => h.vanish y z hzy.symm⟩

lemma row (z : Z) : Measurable (L z) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

lemma row_energy (z : Z) (k : ℕ) (hk : k ≠ 0) :
    (∫⁻ y, ‖L z y‖ₑ ^ k ∂intensity 2 α) ≤
      ENNReal.ofReal C ^ k * intensity 2 α A := by
  refine le_trans (b:=∫⁻ y, A.indicator (fun _ => ENNReal.ofReal C ^ k) y ∂intensity 2 α)
    (lintegral_mono fun y => ?_) ?_
  · by_cases hy : y ∈ A
    · rw [indicator_of_mem hy,Real.eNorm_eq_ofReal_abs]
      exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (h.bounded z y)) k
    · simp [hy,h.vanish z y (Or.inr hy),hk]
  · rw [lintegral_indicator h.set,setLIntegral_const]

lemma row_domain (z : Z) : Ordered.Domain (intensity 2 α) (L z) := by
  have hA := h.finite
  refine Ordered.Domain.of_moments (h.row z) ?_ ?_
  · have e := h.row_energy z 1 one_ne_zero
    rw [pow_one] at e
    simp only [pow_one] at e
    exact ne_top_of_le_ne_top (by finiteness) e
  · exact ne_top_of_le_ne_top (by finiteness) (h.row_energy z 2 (by norm_num))

lemma energy (k l : ℕ) (hk : k ≠ 0) (hl : l ≠ 0) :
    (∫⁻ z, (∫⁻ y, ‖L z y‖ₑ ^ k ∂intensity 2 α) ^ l ∂intensity 2 α) ≠ ∞ := by
  let B := (ENNReal.ofReal C ^ k * intensity 2 α A)^l
  have hA := h.finite
  have hi : (∫⁻ z, A.indicator (fun _ => B) z ∂intensity 2 α) ≠ ∞ := by
    rw [lintegral_indicator h.set,setLIntegral_const]
    unfold B
    finiteness
  refine ne_top_of_le_ne_top hi (lintegral_mono fun z => ?_)
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact pow_le_pow_left₀ bot_le (h.row_energy z k hk) l
  · have he (y : Z) := h.vanish z y (Or.inl hz)
    simp [hz,he,hk,hl]

lemma mixed (k : ℕ) (hk : k ≠ 0) :
    (∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ k ∂intensity 2 α ∂intensity 2 α) ≠ ∞ := by
  simpa only [pow_one] using h.energy k 1 hk one_ne_zero

lemma pair (hb : ∀ z y, z.1 ≤ y.1 → L z y = 0) : Pair α L := by
  refine ⟨h.meas,hb,h.meas.aestronglyMeasurable,?_⟩
  change (∫⁻ u, ‖uncurry L u‖ₑ ∂(intensity 2 α).prod (intensity 2 α)) < ∞
  rw [lintegral_prod _ h.meas.eNorm.aemeasurable]
  simpa only [pow_one,uncurry] using! (h.mixed 1 one_ne_zero).lt_top

lemma double_four (hN : SatisfiesMecke N P (intensity 2 α))
    (hb : ∀ z y, z.1 ≤ y.1 → L z y = 0) :
    (∫⁻ ω, ‖double α L (N ω)‖ₑ ^ (4:ℕ) ∂P) ≠ ∞ := by
  have h₂ := h.mixed 2 (by norm_num)
  have hr := h.energy 2 2 (by norm_num) (by norm_num)
  have hc := h.flip.energy 2 2 (by norm_num) (by norm_num)
  have h₄ := h.mixed 4 (by norm_num)
  exact ne_top_of_le_ne_top (by finiteness) (Positive.Moment.double_fourth hN (h.pair hb) h₂)

lemma single_four (hN : SatisfiesMecke N P (intensity 2 α)) :
    (∫⁻ z, ∫⁻ ω, ‖single α (L z) (N ω)‖ₑ ^ (4:ℕ) ∂P ∂intensity 2 α) ≠ ∞ := by
  have hr := h.energy 2 2 (by norm_num) (by norm_num)
  have h₄ := h.mixed 4 (by norm_num)
  have hm : Measurable fun z => ∫⁻ y, ‖L z y‖ₑ ^ (2:ℕ) ∂intensity 2 α :=
    (h.meas.eNorm.pow_const (2:ℕ)).lintegral_prod_right'
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a:=80)
    ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨hr,h₄⟩)) ?_
  rw [← lintegral_add_left (hm.pow_const (2:ℕ)),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply lintegral_mono
  intro z
  have he := Positive.Moment.scalar_fourth hN (Positive.Moment.det_domain (h.row_domain z))
  simp only [lintegral_const,measure_univ,mul_one] at he
  exact he
end Box


/-- Insertion of the point z into the two deterministic links. -/
def insertion (α : ℝ) (L : Z → Z → ℝ) (z : Z) (n : Env) :=
  single α (L z) n + single α (fun y => L y z) n

lemma pow_four (x y : ℝ) : ‖x+y‖ₑ^(4:ℕ) ≤ 8 * (‖x‖ₑ^(4:ℕ) + ‖y‖ₑ^(4:ℕ)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖ₑ ‖y‖ₑ
    (show 1 ≤ ((4:ℕ):ℝ) by norm_num)
  rw [show ((4:ℕ):ℝ)-1=((3:ℕ):ℝ) by norm_num] at h
  norm_num [ENNReal.rpow_natCast] at h
  exact (pow_le_pow_left₀ bot_le (eNorm_add_le x y) 4).trans h

lemma single_param (N : Kernel Ω Z) [IsSFiniteKernel N] (α : ℝ)
    (h : Measurable (uncurry L)) : Measurable fun v : Z × Ω => single α (L v.1) (N v.2) := by
  let κ : Kernel (Z × Ω) Z := N.comap (@Prod.snd Z Ω) measurable_snd
  have hm : Measurable (uncurry (fun v : Z × Ω => L v.1)) :=
    h.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right (κ:=κ)).measurable.sub
    (hm.stronglyMeasurable.integral_kernel_prod_right (κ:=Kernel.const _ (intensity 2 α))).measurable

namespace Box
variable (h : Box α L A C)
include h

lemma insertion_meas (N : Kernel Ω Z) [IsSFiniteKernel N] :
    Measurable (uncurry fun z ω => insertion α L z (N ω)) :=
  (single_param N α h.meas).add (single_param N α h.flip.meas)

lemma section_meas (N : Kernel Ω Z) [IsSFiniteKernel N] (z : Z) :
    Measurable fun ω => insertion α L z (N ω) :=
  (single_meas α (h.row z)).add (single_meas α (h.flip.row z))

lemma insertion_four (hN : SatisfiesMecke N P (intensity 2 α)) :
    (∫⁻ z, ∫⁻ ω, ‖insertion α L z (N ω)‖ₑ ^ (4:ℕ) ∂P ∂intensity 2 α) ≠ ∞ := by
  have he := h.single_four hN
  have he' := h.flip.single_four hN
  have hm : Measurable (fun z => ∫⁻ ω, ‖single α (L z) (N ω)‖ₑ ^ (4:ℕ) ∂P) :=
    ((single_param N α h.meas).eNorm.pow_const (4:ℕ)).lintegral_prod_right'
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (a:=8) ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨he,he'⟩)) ?_
  rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  have hmz : Measurable (fun ω => ‖single α (L z) (N ω)‖ₑ ^ (4:ℕ)) :=
    (single_meas α (h.row z)).eNorm.pow_const _
  rw [← lintegral_add_left hmz,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono fun _ => pow_four _ _

lemma inserted (hN : SatisfiesMecke N P (intensity 2 α)) (z : Z) :
    ∀ᵐ ω ∂P, ∀ y, insertion α L z (N ω + Measure.dirac y) - insertion α L z (N ω) =
      L z y + L y z := by
  have h₁ := single_insert hN (h.row z) (h.row_domain z).int
  have h₂ := single_insert hN (h.flip.row z) (h.flip.row_domain z).int
  filter_upwards [h₁,h₂] with ω hω hω'
  intro y
  rw [insertion,insertion,hω y,hω' y]
  ring

lemma pair_insert (hN : SatisfiesMecke N P (intensity 2 α))
    (hb : ∀ z y, z.1 ≤ y.1 → L z y = 0) (z : Z) :
    ∀ᵐ ω ∂P, double α L (N ω + Measure.dirac z) - double α L (N ω) =
      insertion α L z (N ω) := by
  filter_upwards [(h.pair hb).insert hN z (h.flip.row_domain z).int] with ω hω
  rw [hω,add_sub_cancel_left,insertion]
end Box

end NonlinearEW.Sharp
