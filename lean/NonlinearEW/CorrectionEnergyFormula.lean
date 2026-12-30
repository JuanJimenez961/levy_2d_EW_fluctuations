import NonlinearEW.CorrectionEnergyReduce

/-!
# Exact rescaled integral formula for the retained energy

The mark variables x and y below are independent exponentials.
The positive part in the formula accounts for the loss at time zero.
It is kept even for arbitrarily small coupling constants.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open Real
open NonlinearEW.Positive (marks marks_ae marks_rpow fromLog fromLog_pos fromLog_vertical
  sizes sizes_dilation sizes_integral logarithmic_size)
namespace EnergyChange

abbrev Triple := SpaceTime 2 × ℝ × ℝ
def law : Measure Triple := volume.prod (marks.prod marks)

def shift (α β M s : ℝ) := (2-α) *
  (log s + log (gap α) - log (fluctScale α β) - 2*log M)

def duration (α β M s x y : ℝ) :=
  fluctScale α β ^ (2-α) * max 0 (x+y + shift α β M s)

def row (α β M : ℝ) (k : Bool) (p : Triple) :=
  D.phi p.1 ^ 2 *
    (multiplier k (fromLog (2-α) M p.2.1) (fromLog (2-α) M p.2.2) *
      duration α β M p.1.1 p.2.1 p.2.2)

lemma row_meas (α β M : ℝ) (k : Bool) : Measurable (row D α β M k) := by
  unfold row duration shift
  have hf := phi_meas D
  exact ((hf.comp measurable_fst).pow_const 2).mul
    ((multiplier_meas k ((fromLog_meas _ _).comp measurable_snd.fst)
      ((fromLog_meas _ _).comp measurable_snd.snd)).mul (by fun_prop))

include hα h₂ hβ hM in
lemma row_nn (k : Bool) (p : Triple) : 0 ≤ row D α β M k p := by
  have hm := zero_lt_one.trans_le hM
  exact mul_nonneg (sq_nonneg _) (mul_nonneg
    (multiplier_nn k (fromLog_pos hm _ _).le (fromLog_pos hm _ _).le)
    (mul_nonneg (Real.rpow_nonneg (fluctScale_pos hα h₂ hβ).le _) (le_max_left _ _)))

include hα h₂ hβ in
lemma scale_identity :
    fluctScale α β ^ 2 = g α (strength α β) * (2-α) * fluctScale α β ^ (2-α) := by
  have ht := sub_pos.mpr h₂
  have he : g α (strength α β) * (2-α) = fluctScale α β ^ α := by
    change _ = scale α (strength α β) ^ α
    rw [scale_pow hα h₂ (strength_pos hα hβ).le,g]
    field_simp
  rw [he,←Real.rpow_add (fluctScale_pos hα h₂ hβ),add_sub_cancel,Real.rpow_two]

include hα h₂ hβ hM in
lemma log_delay (s x y : ℝ) :
    (2-α) * max 0 (log s -
      log (fluctScale α β * fromLog (2-α) M x * fromLog (2-α) M y / gap α)) =
      max 0 (x+y + shift α β M s) := by
  have ht := sub_pos.mpr h₂
  have hm := zero_lt_one.trans_le hM
  have ha := fluctScale_pos hα h₂ hβ
  rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
  congr 1
  rw [log_div (mul_pos (mul_pos ha (fromLog_pos hm _ _)) (fromLog_pos hm _ _)).ne'
    (gap_pos h₂).ne',
    log_mul (mul_pos ha (fromLog_pos hm _ _)).ne' (fromLog_pos hm _ _).ne',
    log_mul ha.ne' (fromLog_pos hm _ _).ne',fromLog,fromLog,
    log_mul hm.ne' (exp_pos _).ne',log_mul hm.ne' (exp_pos _).ne',log_exp,log_exp,shift]
  field_simp
  ring

include hα h₂ hβ hM in
lemma body_integral (k : Bool) (q : SpaceTime 2) (x y : ℝ) :
    (∫⁻ r, body D α β k q (fromLog (2-α) M x) (fromLog (2-α) M y) r) =
      ENNReal.ofReal (g α (strength α β) / (4*π)) *
      ENNReal.ofReal (row D α β M k (q,x,y)) := by
  have hm := zero_lt_one.trans_le hM
  have ha := fluctScale_pos hα h₂ hβ
  have hu := fromLog_pos hm (2-α) x
  have hv := fromLog_pos hm (2-α) y
  have hp := multiplier_nn k hu.le hv.le
  have hd := div_pos (mul_pos (mul_pos ha hu) hv) (gap_pos h₂)
  have hk := g_pos h₂ (strength_pos hα hβ)
  by_cases hs : 0 < q.1
  · unfold body
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,slab_mass q hs hd,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [row,duration]
    rw [← log_delay hα h₂ hβ hM,scale_identity hα h₂ hβ]
    ring
  have hz : D.phi q = 0 := by simp [Flat.Probe.phi,hs]
  simp [row,body,hz]

include hα h₂ hβ hM in
theorem formula (k : Bool) :
    amount D α β M k =
      (M^(2-α))^2 * (g α (strength α β) / (4*π)) *
        ∫ p, row D α β M k p ∂law := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (2-α)
  have hk := g_pos h₂ (strength_pos hα hβ)
  rw [amount_nested D hα h₂ hβ hM,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (row_nn D hα h₂ hβ hM k)) (row_meas D _ _ _ k).aestronglyMeasurable]
  have hr := (row_meas D α β M k).ennreal_ofReal
  have he : (∫⁻ p, ENNReal.ofReal (row D α β M k p) ∂law) =
      ∫⁻ q, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (row D α β M k (q,x,y)) ∂marks ∂marks ∂volume := by
    rw [law,lintegral_prod _ hr.aemeasurable]
    refine lintegral_congr fun q => ?_
    exact lintegral_prod _ (hr.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [he]
  simp_rw [body_integral D hα h₂ hβ hM,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_assoc]

end EnergyChange
end NonlinearEW.Sharp.Expansion
