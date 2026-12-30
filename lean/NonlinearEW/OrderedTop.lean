import NonlinearEW.OrderedFull

/-!
# Restoring marks above the admissibility cap

This estimate also applies to the transition density. The deterministic
rate combines the Möbius error and the cost of removing large marks,
with the coupling, cap and time dependence kept explicit.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}

theorem high_tail (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : IsHarmonic heat volume s g) (ha : 1 < α) (hβ : 0 ≤ β)
    (hb : 0 < b) (hL : b ≤ L) (hq : s ≤ q.1) (hf : g q ≠ ∞) :
    (∫⁻ ω, ‖(upper α β b s g q (N ω)).toReal -
      (sol heat (weight β b L) s g (mass α β b L) (N ω) q).toReal‖ₑ ∂P) ≤
      2 * ENNReal.ofReal (massTop α β L * (q.1-s)) * g q := by
  have hm : mass α β b L ≤ massTop α β b := by
    rw [← mass_add_massTop α β b L]
    exact le_add_of_nonneg_right (massTop_nonneg ha hβ (hb.trans_le hL))
  have he := lintegral_sol_sub_le heat s g hN isTransitionDensity_heat
    (measurable_weight β b L) (measurable_weightTop β b) (weight_le_weightTop β b L)
    hg (mass_nonneg ha hβ hb hL) hm (lintegral_weight ha hβ hb hL)
      (lintegral_weightTop ha hβ hb) q hq hf
  have hd : massTop α β b - mass α β b L = massTop α β L := by
    rw [← mass_add_massTop α β b L,add_sub_cancel_left]
  rw [hd] at he
  refine (lintegral_mono fun _ => enorm_toReal_sub_toReal_le _ _).trans
    (he.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl))
  linarith [Real.add_one_le_exp (-(massTop α β L * (q.1-s)))]

def approximationRate (e : Ends) (α κ M T : ℝ) :=
  (16 * badConstant 0 T + 4*(1+T)) * κ * M ^ (1-α) * signedFactor e (2-α) T

namespace RangeData

lemma mass_identity (h : RangeData α β L t T κ G) :
    massTop α β L = κ * (β*L)^(1-α) * (2-α)^2 / (α-1) := by
  have he : β^α * β^(1-α) = β := by
    rw [← Real.rpow_add h.coupling,add_sub_cancel,Real.rpow_one]
  rw [massTop,Real.mul_rpow h.coupling.le h.cutoff.le]
  calc
    _ = α * (β^α * β^(1-α)) / (α-1) * L^(1-α) := by rw [he]
    _ = (α * β^α) * β^(1-α) * L^(1-α) / (α-1) := by ring
    _ = _ := by rw [h.scale]; ring

lemma factor_pos (h : RangeData α β L t T κ G) (e : Ends) :
    0 < signedFactor e (2-α) T := by
  rw [NonlinearEW.Positive.signedFactor_eq]
  exact mul_pos (NonlinearEW.Positive.badFactor_pos e (sub_pos.mpr h.upper)
    (h.pos.trans_le h.horizon)) (sub_pos.mpr h.upper)

lemma errorRate_pos (h : RangeData α β L t T κ G) (e : Ends) :
    0 < errorRate e α κ (β*L) T :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (NonlinearEW.Positive.badConstant_pos zero_lt_one (h.pos.trans_le h.horizon))) h.lambda)
      (Real.rpow_pos_of_pos h.size _)) (h.factor_pos e)

lemma rate_le (h : RangeData α β L t T κ G) (e : Ends) :
    errorRate e α κ (β*L) T + 2 * (massTop α β L * t) ≤ approximationRate e α κ (β*L) T := by
  have hτ := sub_pos.mpr h.upper
  have hτ' : 2-α ≤ 1 := by linarith [h.alpha]
  have ht := h.pos
  have hT := h.pos.trans_le h.horizon
  have h₁ : t * (2-α)^2 ≤ (1+T) * signedFactor e (2-α) T := by
    unfold signedFactor
    split
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [h.horizon,sq_nonneg T]) (sq_nonneg _)
    · rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right ht.le hτ').trans (by linarith [h.horizon])) hτ.le
  have h₂ : massTop α β L ≤ 2 * (κ * (β*L)^(1-α) * (2-α)^2) := by
    rw [h.mass_identity]
    have hp := mul_nonneg (mul_nonneg h.lambda.le
      (Real.rpow_nonneg h.size.le (1-α))) (sq_nonneg (2-α))
    rw [div_le_iff₀ (sub_pos.mpr h.alpha)]
    nlinarith only [mul_le_mul_of_nonneg_right h.lower hp]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (mul_nonneg h.lambda.le (Real.rpow_nonneg h.size.le (1-α))))
  unfold approximationRate errorRate
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ ht.le]

lemma rate_pos (h : RangeData α β L t T κ G) (e : Ends) :
    0 < approximationRate e α κ (β*L) T := by
  have he := h.errorRate_pos e
  have hM := massTop_nonneg h.alpha h.coupling.le h.cutoff
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg he
    (mul_nonneg (by norm_num) (mul_nonneg hM h.pos.le))) (h.rate_le e)

theorem masked_upper (h : RangeData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hg : IsHarmonic heat volume 0 g)
    (hf : ∀ q, 0 ≤ q.1 → g q ≠ ∞) (hb : 0 < b) (hL : b ≤ L) (e : Ends) (x : Fin 2 → ℝ) :
    (∫⁻ ω, ‖masked α (weight β b L) 0 g (atomChi e (2-α) (β*L) t β) (t,x) (N ω) -
      (Ordered.upper α β b 0 g (t,x) (N ω)).toReal‖ₑ ∂P) ≤
      g (t,x) * ENNReal.ofReal (approximationRate e α κ (β*L) T) := by
  have hi := h.masked_band hN hg hf hb hL e x
  have hj := high_tail hN hg h.alpha h.coupling.le hb hL (q:=(t,x)) h.pos.le (hf _ h.pos.le)
  simp only [sub_zero] at hj
  let χ := atomChi (X:=Fin 2 → ℝ) e (2-α) (β*L) t β
  let f := fun ω => masked α (weight β b L) 0 g χ (t,x) (N ω)
  let v := fun ω => (sol heat (weight β b L) 0 g (mass α β b L) (N ω) (t,x)).toReal
  let u := fun ω => (Ordered.upper α β b 0 g (t,x) (N ω)).toReal
  have mf : Measurable f :=
    (measurable_masked (measurable_weight _ _ _) hg.measurable 0 α (atomChi_mask e _ _ _ _)).comp
      (measurable_const.prodMk N.measurable)
  have mv : Measurable v :=
    ((measurable_sol_kernel heat _ 0 g measurable_heat (measurable_weight _ _ _)
      hg.measurable (mass α β b L) N).comp (measurable_const.prodMk measurable_id)).ennreal_toReal
  calc
    _ ≤ ∫⁻ ω, ‖f ω - v ω‖ₑ + ‖u ω - v ω‖ₑ ∂P := by
      refine lintegral_mono fun ω => ?_
      exact (sub_sub_sub_cancel_right (f ω) (u ω) (v ω)) ▸
        (eNorm_sub_le (a:=f ω - v ω) (b:=u ω - v ω))
    _ ≤ g (t,x) * ENNReal.ofReal (errorRate e α κ (β*L) T) +
        2 * ENNReal.ofReal (massTop α β L * t) * g (t,x) := by
      rw [lintegral_add_left (show Measurable (fun ω => ‖f ω - v ω‖ₑ) from (mf.sub mv).eNorm)]
      exact add_le_add hi hj
    _ ≤ _ := by
      have hM := massTop_nonneg h.alpha h.coupling.le h.cutoff
      rw [mul_comm _ (g (t,x)),← mul_add,← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (h.errorRate_pos e).le
          (mul_nonneg (by norm_num) (mul_nonneg hM h.pos.le))]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (h.rate_le e))

end RangeData
end NonlinearEW.Ordered
