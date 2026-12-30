import NonlinearEW.SharpSecondThinSpot
import NonlinearEW.SharpSecondThinHeat
import NonlinearEW.SharpSecondThinMarks
import NonlinearEW.SharpSecondThinBox

/-!
# A lower bound for the deterministic energy of the ordered witness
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

def marker (α a : ℝ) (m : ℝ) := mark α a (level α) m ^ 2

def later (α a d r : ℝ) := Stein.product (spotTest D d r) (marker α a)

def earlier (α a d : ℝ) (z : Z) :=
  Stein.product (packet α d (z.1,z.2.1)) (marker α a)

lemma later_nn (α a d r : ℝ) (z : Z) : 0 ≤ later D α a d r z :=
  mul_nonneg (spotTest_nn D _ _ _) (sq_nonneg _)

lemma earlier_nn (α a d : ℝ) (z y : Z) : 0 ≤ earlier α a d z y :=
  mul_nonneg (packet_nn _ _ _ _) (sq_nonneg _)

lemma L_lower (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a) (hd : 0 < d)
    (hb : level α ≤ b) (r : ℝ) (z y : Z) :
    later D α a d r z * fluctScale α β ^ 2 * earlier α a d z y ≤
      L D α β a b d r z y ^ 2 := by
  unfold later earlier Stein.product marker
  by_cases hm : mask D α d r z y
  · rw [L_eq D hα h₂ hβ ha hd hm,mark_eq hb hm.2.2.1,mark_eq hb hm.2.2.2,
      spotTest,indicator_of_mem hm.1]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (packet_le α d (z.1,z.2.1) (y.1,y.2.1))
        (sq_nonneg _)) (by positivity)) ?_
    dsimp only
    apply le_of_eq
    ring
  · rw [L,ite_eq_right hm]
    unfold mask at hm
    push Not at hm
    by_cases hz : (z.1,z.2.1) ∈ spot D d r
    · by_cases hy : (y.1,y.2.1) ∈ near α d (z.1,z.2.1)
      · by_cases hu : z.2.2 ≤ level α
        · have hw : y.2.2 ∉ Ioc a (level α) := fun hw => (hm hz hy hu).not_ge hw.2
          simp [mark,hw]
        · have hw : z.2.2 ∉ Ioc a (level α) := fun hw => hu hw.2
          simp [mark,hw]
      · simp [packet,hy]
    · simp [spotTest,hz]

lemma outer_integrable {F : Z → Z → ℝ} {A : Set Z} (hF : Box α F A C) :
    Integrable (fun z => ∫ y, F z y ^ 2 ∂intensity 2 α) (intensity 2 α) := by
  suffices h : Integrable (fun v => uncurry F v ^ 2)
      ((intensity 2 α).prod (intensity 2 α)) from h.integral_prod_left
  have hm := hF.meas.pow_const (2:ℕ)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ v, ‖uncurry F v ^ 2‖ₑ ∂(intensity 2 α).prod (intensity 2 α)) < ∞
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  simp_rw [eNorm_pow]
  exact (hF.mixed 2 (by decide)).lt_top



def lowCost (d r : ℝ) :=
  spotMass D d r * markFloor * (2*core^2*markFloor)

lemma lowCost_pos (hp : 0 < spotMass D d r) : 0 < lowCost D d r :=
  mul_pos (mul_pos hp markFloor_pos) (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos core_pos)) markFloor_pos)

lemma energy_row (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 < a) (hal : a ≤ level α) (hb : level α ≤ b)
    (hm : markFloor ≤ ∫ m, marker α a m ∂levyMeasure α)
    (hd : 0 < d) (hlog : -1/2 ≤ (2-α)*Real.log (width d))
    (r : ℝ) (z : Z) :
    later D α a d r z * fluctScale α β ^ 2 * (2*core^2/(2-α)*markFloor) ≤
      ∫ y, L D α β a b d r z y ^ 2 ∂intensity 2 α := by
  have hL := (box D hα h₂ hβ ha hd hb r).row_domain z
  have hi := (memLp_two_iff_integrable_sq hL.lp.aestronglyMeasurable).mp hL.lp
  have hw : Integrable (marker α a) (levyMeasure α) := (mark_square hα h₂ ha hal).1
  have he : (∫ y, earlier α a d z y ∂intensity 2 α) =
      (∫ v, packet α d (z.1,z.2.1) v) * ∫ m, marker α a m ∂levyMeasure α :=
    (Stein.separated (packet_int α d (z.1,z.2.1)) hw).2
  have hl := mul_nonneg (later_nn D α a d r z) (sq_nonneg (fluctScale α β))
  calc
    _ ≤ later D α a d r z * fluctScale α β ^ 2 *
        (∫ y, earlier α a d z y ∂intensity 2 α) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (packet_mass hd h₂ hlog _) hm
        markFloor_pos.le (integral_nonneg (packet_nn _ _ _))) hl
    _ ≤ _ := by
      rw [←integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun y =>
        mul_nonneg hl (earlier_nn _ _ _ _ y)) hi
        (ae_of_all _ (L_lower D hα h₂ hβ ha.le hd hb r z))

theorem energy (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 < a) (hal : a ≤ level α) (hb : level α ≤ b)
    (hm : markFloor ≤ ∫ m, marker α a m ∂levyMeasure α)
    (hd : 0 < d) (hlog : -1/2 ≤ (2-α)*Real.log (width d))
    (r : ℝ) :
    lowCost D d r * (fluctScale α β ^ 2 / (2-α)) ≤
      ∫ z, ∫ y, L D α β a b d r z y ^ 2 ∂intensity 2 α ∂intensity 2 α := by
  have hi := outer_integrable (box D hα h₂ hβ ha hd hb r)
  have hw : Integrable (marker α a) (levyMeasure α) := (mark_square hα h₂ ha hal).1
  have he : (∫ z, later D α a d r z ∂intensity 2 α) =
      spotMass D d r * ∫ m, marker α a m ∂levyMeasure α :=
    (Stein.separated (spotTest_int D d r) hw).2
  have ht := sub_pos.mpr h₂
  have hc : 0 ≤ 2*core^2/(2-α)*markFloor :=
    mul_nonneg (by positivity) markFloor_pos.le
  calc
    _ = spotMass D d r * markFloor * fluctScale α β ^ 2 *
        (2 * core^2 / (2-α) * markFloor) := by unfold lowCost; ring
    _ ≤ ∫ z, later D α a d r z * fluctScale α β ^ 2 *
        (2 * core^2 / (2-α) * markFloor) ∂intensity 2 α := by
      rw [integral_mul_const,integral_mul_const,he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (spotMass_nn D d r)) (sq_nonneg _)) hc
    _ ≤ _ := integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (mul_nonneg (later_nn D _ _ _ _ z) (sq_nonneg _)) hc) hi
      (ae_of_all _ (energy_row D hα h₂ hβ ha hal hb hm hd hlog r))



lemma scale_min (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (hs : fluctScale α β ≤ 1) (hτ : 2-α ≤ g α (strength α β)) :
    Real.exp (-2) * g α (strength α β) ≤ fluctScale α β^2 / (2-α) := by
  have ht := sub_pos.mpr h₂
  have hg := g_pos h₂ (strength_pos hα hβ)
  have hp := fluctScale_pos hα h₂ hβ
  have he : fluctScale α β ^ α = g α (strength α β) * (2-α) := by
    rw [g,show fluctScale α β ^ α = strength α β / (2-α)
      from scale_pow hα h₂ (strength_pos hα hβ).le]
    field_simp
  have hm : (2-α)^2 ≤ fluctScale α β := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hτ ht.le).trans
      (he.ge.trans (Real.rpow_le_self_of_le_one hp.le hs hα.le))
  have hw : Real.exp (-2) ≤ fluctScale α β^(2-α) := by
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) hm ht.le)
    rw [Real.rpow_def_of_pos (sq_pos_of_pos ht),Real.log_pow,Nat.cast_ofNat,
      Real.exp_le_exp]
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)) ht.le
    rw [Real.log_inv,sub_mul,inv_mul_cancel₀ ht.ne'] at hl
    linarith
  rw [le_div_iff₀ ht,mul_assoc,←he,←Real.rpow_two]
  exact (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hp.le _)).trans_eq
    (by rw [← Real.rpow_add hp,sub_add_cancel])

def signal (d r : ℝ) := lowCost D d r * Real.exp (-2)

lemma signal_pos (hp : 0 < spotMass D d r) : 0 < signal D d r :=
  mul_pos (lowCost_pos D hp) (Real.exp_pos _)

theorem pairing (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 < a) (hal : a ≤ level α) (hb : level α ≤ b)
    (hm : markFloor ≤ ∫ m, marker α a m ∂levyMeasure α)
    (hd : 0 < d) (hlog : -1/2 ≤ (2-α)*Real.log (width d))
    (hp : 0 < spotMass D d r)
    (hs : fluctScale α β ≤ 1) (hτ : 2-α ≤ g α (strength α β)) :
    Integrable (fun ω => (Y D N α β a b ω - J D α a b (N ω)) *
      double α (L D α β a b d r) (N ω)) P ∧
    signal D d r * g α (strength α β) ≤
      ∫ ω, (Y D N α β a b ω - J D α a b (N ω)) *
        double α (L D α β a b d r) (N ω) ∂P := by
  obtain ⟨hi,he⟩ := witness_energy D hN hα h₂ hβ ha (hal.trans hb)
    (box D hα h₂ hβ ha hd hb r) (L_cut D α β a b d r)
  refine ⟨hi,?_⟩
  rw [he,signal,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (scale_min hα h₂ hβ hs hτ) (lowCost_pos D hp).le).trans
    (energy D hα h₂ hβ ha hal hb hm hd hlog r)


end Thin

end NonlinearEW.Sharp
