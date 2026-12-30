import NonlinearEW.PositiveTimeProduct
import StablePAM.Comparison.CovarianceMecke

/-! # Conditional contraction of the second moment before a fixed time -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

attribute [local irreducible] before current

def stopped (s : ℝ) (F : Input d) : Input d :=
  fun z m => if z.1 < s then F z m else 0

def Past (s : ℝ) (H : Env d → ℝ) : Prop :=
  ∀ z : Jump d, ∀ m, s ≤ z.1 → H (m + Measure.dirac z) = H m

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem stopped_domain (hf : PredictableDomain N P (intensity d α) F) (s : ℝ) :
    PredictableDomain N P (intensity d α) (stopped s F) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_fst.fst measurable_const)
    hf.meas measurable_const,?_,?_,?_⟩
  · intro z w m h
    unfold stopped
    rw [hf.pred z w m h]
  · refine ne_top_of_le_ne_top hf.first (lintegral_mono fun ω => lintegral_mono fun z => ?_)
    unfold stopped
    split <;> simp
  · refine ne_top_of_le_ne_top hf.second (lintegral_mono fun ω => lintegral_mono fun z => ?_)
    unfold stopped
    split <;> simp

omit [IsSFiniteKernel N] in
theorem stopped_eq (hN : SatisfiesMecke N P (intensity d α)) (F : Input d) (s : ℝ) :
    (fun ω => compInt (stopped s F) (intensity d α) (N ω)) =ᵐ[P]
      fun ω => before α F s (N ω) := by
  filter_upwards [ae_finitize_eq hN] with ω hω
  simp only [compInt,stopped,before,hω,timePrelimit,
    ← integral_indicator (measurable_fst measurableSet_Iio),indicator,mem_preimage,mem_Iio]

theorem pair_past (hN : SatisfiesMecke N P (intensity d α))
    (hf : PredictableDomain N P (intensity d α) F) {s B : ℝ} {H : Env d → ℝ}
    (hH : Measurable H) (hB : ∀ m, |H m| ≤ B) (hp : Past s H) :
    (∫ ω, compInt F (intensity d α) (N ω) * H (N ω) ∂P) =
      ∫ ω, before α F s (N ω) * H (N ω) ∂P := by
  have hd : Measurable (fun v : Jump d × Ω => H (N v.2 + Measure.dirac v.1)) :=
    hH.comp ((N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst))
  have h := stopped_domain hf s
  have he : (∫ ω, before α F s (N ω) * H (N ω) ∂P) =
      ∫ ω, compInt (stopped s F) (intensity d α) (N ω) * H (N ω) ∂P :=
    integral_congr_ae ((stopped_eq hN F s).symm.mono fun _ h => congrArg (· * _) h)
  rw [he,compInt_mul_observable hN hf.meas hf.pred hf.first H (hH.comp N.measurable) hd hB,
    compInt_mul_observable hN h.meas h.pred h.first H (hH.comp N.measurable) hd hB]
  refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only
  rcases lt_or_ge z.1 s with hz|hz
  · rw [stopped,ite_eq_left hz]
  rw [hp _ _ hz,sub_self,mul_zero,mul_zero]

theorem real_sq (x : ℝ) : ENNReal.ofReal (x^2) = ‖x‖ₑ ^ 2 := by
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

omit [IsProbabilityMeasure P] in
private theorem localized_contraction {X Y Z : Ω → ℝ} {B : ℝ}
    (hX : NonlinearEW.Ordered.Domain P X) (hY : Integrable Y P) (hm : Measurable Y)
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ B)
    (n : ℕ) (D : Ω → ℝ) (hD : Measurable D) (hd : ∀ ω, |D ω| ≤ (n:ℝ) * B ^ 2)
    (he : ∀ ω, D ω = if |Y ω| ≤ n then Y ω * Z ω ^ 2 else 0)
    (h : (∫ ω, X ω * D ω ∂P) = ∫ ω, Y ω * D ω ∂P) :
    (∫⁻ ω in {ω | |Y ω| ≤ n}, ‖Y ω‖ₑ ^ 2 * ‖Z ω‖ₑ ^ 2 ∂P) ≤
      ∫⁻ ω, ‖X ω‖ₑ ^ 2 * ‖Z ω‖ₑ ^ 2 ∂P := by
  have hd' : ∀ᵐ ω ∂P, ‖D ω‖ ≤ (n:ℝ) * B ^ 2 := ae_of_all _ hd
  have h₁ := hX.int.mul_bdd hD.aestronglyMeasurable hd'
  have h₂ := hY.mul_bdd hD.aestronglyMeasurable hd'
  have hz : ∀ᵐ ω ∂P, ‖Z ω ^ 2‖ ≤ B ^ 2 := by
    filter_upwards with ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb ω) _
  have h₃ := ((memLp_two_iff_integrable_sq hX.lp.aestronglyMeasurable).mp hX.lp).mul_bdd
    (hZ.pow_const (2:ℕ)).aestronglyMeasurable hz
  have hle : (∫ ω, Y ω * D ω ∂P) ≤ ∫ ω, X ω ^ 2 * Z ω ^ 2 ∂P := by
    have h' : (∫ ω, 2 * (X ω * D ω) - Y ω * D ω ∂P) ≤ ∫ ω, X ω ^ 2 * Z ω ^ 2 ∂P := by
      refine integral_mono ((h₁.const_mul _).sub h₂) h₃ (fun ω => ?_)
      change 2 * (X ω * D ω) - Y ω * D ω ≤ _
      rw [he]
      split
      · nlinarith [sq_nonneg ((X ω - Y ω) * Z ω)]
      · simp only [mul_zero,sub_zero]; positivity
    rw [integral_sub (h₁.const_mul _) h₂,integral_const_mul,h] at h'
    linarith
  have hn : 0 ≤ᵐ[P] (fun ω => Y ω * D ω) := by
    filter_upwards with ω
    change 0 ≤ Y ω * D ω
    rw [he]
    split
    · rw [← mul_assoc,← sq]; positivity
    · simp
  have hn' : 0 ≤ᵐ[P] (fun ω => X ω ^ 2 * Z ω ^ 2) :=
    ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu := ENNReal.ofReal_le_ofReal hle
  rw [ofReal_integral_eq_lintegral_ofReal h₂ hn,
    ofReal_integral_eq_lintegral_ofReal h₃ hn'] at hu
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _),real_sq] at hu
  rw [← lintegral_indicator (measurableSet_le (show Measurable fun ω => |Y ω| from
    continuous_abs.measurable.comp hm) measurable_const)]
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hu
  by_cases hy : |Y ω| ≤ n
  · rw [indicator_of_mem hy,he,ite_eq_left hy,← mul_assoc,← sq,
      ENNReal.ofReal_mul (sq_nonneg _),real_sq,real_sq]
  rw [indicator_of_notMem hy,he,ite_eq_right hy,mul_zero,ENNReal.ofReal_zero]

theorem past_contraction (hN : SatisfiesMecke N P (intensity d α))
    (hf : PredictableDomain N P (intensity d α) F) {s B : ℝ} {H : Env d → ℝ}
    (hH : Measurable H) (hB : ∀ m, |H m| ≤ B) (hp : Past s H) :
    (∫⁻ ω, ‖before α F s (N ω)‖ₑ ^ 2 * ‖H (N ω)‖ₑ ^ 2 ∂P) ≤
      ∫⁻ ω, ‖compInt F (intensity d α) (N ω)‖ₑ ^ 2 * ‖H (N ω)‖ₑ ^ 2 ∂P := by
  have hm : Measurable (before α F s) :=
    (before_meas α hf.meas).comp (measurable_const.prodMk measurable_id)
  let S (n : ℕ) := {ω | |before α F s (N ω)| ≤ n}
  have hS : Monotone S := fun _ _ h _ h' => le_trans h' (Nat.cast_le (α := ℝ) |>.mpr h)
  have hU : ⋃ n, S n = univ := iUnion_eq_univ_iff.mpr fun ω => exists_nat_ge |before α F s (N ω)|
  conv_lhs => rw [← setLIntegral_univ,← hU,setLIntegral_iUnion_of_directed _ hS.directed_le]
  refine iSup_le fun n => ?_
  let D (m : Env d) := if |before α F s m| ≤ n then before α F s m * H m ^ 2 else 0
  have hD : Measurable D := Measurable.ite (measurableSet_le
    (continuous_abs.measurable.comp hm) measurable_const)
    (hm.mul (hH.pow_const (2:ℕ))) measurable_const
  have hd (m : Env d) : |D m| ≤ (n:ℝ) * B ^ 2 := by
    unfold D
    split
    next h =>
      rw [abs_mul,abs_pow]
      exact mul_le_mul h (pow_le_pow_left₀ (abs_nonneg _) (hB _) _) (sq_nonneg _)
        (Nat.cast_nonneg _)
    rw [abs_zero]; positivity
  have hp' : Past s D := by
    intro z m h
    unfold D
    rw [before_dirac _ hf.pred _ _ _ h,hp _ _ h]
  exact localized_contraction (hf.one_step hN).1
    (((stopped_domain hf s).one_step hN).1.int.congr (stopped_eq hN F s))
    (hm.comp N.measurable) (hH.comp N.measurable) (fun ω => hB _)
    n (fun ω => D (N ω)) (hD.comp N.measurable) (fun ω => hd _) (fun _ => rfl)
    (pair_past hN hf hD hd hp')

end NonlinearEW.Positive.Moment
