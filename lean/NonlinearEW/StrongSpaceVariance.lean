import NonlinearEW.HilbertMap
import NonlinearEW.HilbertParseval

/-!
# Extending variance inequalities from a dense family of scalar evaluations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace



open NonlinearEW.Hilbert
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
  {X : Ω → H} {F : Input d H} {C : ℝ≥0∞}
  {A : H →L[ℝ] ℝ} {f : ℕ → H →L[ℝ] ℝ}

omit [MeasurableSpace H] [BorelSpace H] in
lemma test_limit (ht : Tendsto f atTop (𝓝 A)) (x : H) :
    Tendsto (fun i => ‖f i x‖ₑ ^ 2) atTop (𝓝 (‖A x‖ₑ ^ 2)) := by
  have he := ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto A).comp ht
  simp only [←ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.tendsto_ofReal (he.norm.pow 2)

omit [InnerProductSpace ℝ H] [BorelSpace H] in
lemma square_finite (F : Input d H) : (∫⁻ q, ‖F.val q‖ₑ ^ 2) ≠ ∞ := by
  simp only [←ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal F.sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

lemma test_square_limit (F : Input d H) (ht : Tendsto f atTop (𝓝 A)) :
    Tendsto (fun i => ∫⁻ q, ‖f i (F.val q)‖ₑ ^ 2) atTop
      (𝓝 (∫⁻ q, ‖A (F.val q)‖ₑ ^ 2)) := by
  obtain ⟨B,hB⟩ := ht.norm.bddAbove_range
  have hb (i : ℕ) : ‖f i‖ ≤ B := hB (mem_range_self i)
  have h₀ := (norm_nonneg _).trans (hb 0)
  apply tendsto_lintegral_filter_of_dominated_convergence
    (fun q => ENNReal.ofReal B ^ 2 * ‖F.val q‖ₑ^2)
  · exact Eventually.of_forall fun i => ((f i).continuous.measurable.comp F.meas).eNorm.pow_const _
  · refine Eventually.of_forall fun i => ae_of_all _ fun q => ?_
    rw [←mul_pow,←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_mul h₀]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal
      (((f i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)))) _
  · rw [lintegral_const_mul _ (F.meas.eNorm.pow_const _)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (square_finite F)
  · exact ae_of_all _ fun q => test_limit ht (F.val q)

lemma extend_variance (hx : Measurable X) (ht : Tendsto f atTop (𝓝 A)) (hc : C ≠ ∞)
    (h : ∀ n, (∫⁻ ω, ‖f n (X ω)‖ₑ^2 ∂P) ≤ (∫⁻ q, ‖f n (F.val q)‖ₑ^2) * C) :
    (∫⁻ ω, ‖A (X ω)‖ₑ^2 ∂P) ≤ (∫⁻ q, ‖A (F.val q)‖ₑ^2) * C := by
  have he := (ENNReal.continuous_mul_const hc).continuousAt.tendsto.comp (test_square_limit F ht)
  have hm (n) : Measurable (fun ω => ‖f n (X ω)‖ₑ^2) :=
    ((f n).continuous.measurable.comp hx).eNorm.pow_const _
  refine le_trans ?_ ((liminf_le_liminf (u:=fun n => (∫⁻ q, ‖f n (F.val q)‖ₑ^2) * C)
    (Eventually.of_forall h)).trans_eq he.liminf_eq)
  have hc' (ω) := (test_limit ht (X ω)).liminf_eq
  exact (le_of_eq (lintegral_congr fun ω => (hc' ω).symm)).trans (lintegral_liminf_le hm)

/-- Simultaneous domination of all scalar second moments by the covariance
of the deterministic Hilbert input. -/
structure Dominated (P : Measure Ω) (F : Input d H) (X : Ω → H) (C : ℝ≥0∞) : Prop where
  meas : Measurable X
  variance : ∀ A : H →L[ℝ] ℝ,
    (∫⁻ ω, ‖A (X ω)‖ₑ^2 ∂P) ≤ (∫⁻ q, ‖A (F.val q)‖ₑ^2) * C

lemma Dominated.operator [CompleteSpace H] [SecondCountableTopology H]
    (h : Dominated P F X C) (T : H →L[ℝ] H) :
    (∫⁻ ω, ‖T (X ω)‖ₑ^2 ∂P) ≤ (∫⁻ q, ‖T (F.val q)‖ₑ^2) * C := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ H
  have hx : Measurable (fun ω => T (X ω)) := T.continuous.measurable.comp h.meas
  have hf : Measurable (fun q => T (F.val q)) := T.continuous.measurable.comp F.meas
  rw [integral_parseval b hx,integral_parseval b hf,← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun i => h.variance ((innerSL ℝ (b i)).comp T)



omit [BorelSpace H] in
lemma Dominated.mono {D : ℝ≥0∞} (h : Dominated P F X C) (hc : C ≤ D) :
    Dominated P F X D :=
  ⟨h.meas,fun A => (h.variance A).trans (mul_le_mul_right hc _)⟩

lemma Dominated.smul (h : Dominated P F X C) (a : ℝ) :
    Dominated P F (fun ω => a • X ω) (C * ‖a‖ₑ^2) := by
  refine ⟨measurable_const.smul h.meas,fun A => ?_⟩
  simp_rw [map_smul,smul_eq_mul,eNorm_mul,mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),←mul_assoc,mul_comm (‖a‖ₑ^2)]
  exact mul_le_mul_left (h.variance A) _

omit [BorelSpace H] in
lemma Dominated.zero (P : Measure Ω) (F : Input d H) (C : ℝ≥0∞) :
    Dominated P F (fun _ => 0) C :=
  ⟨measurable_const, fun _ => by simp⟩

lemma Dominated.mean [CompleteSpace H] [SecondCountableTopology H] [IsProbabilityMeasure P]
    (h : Dominated P F X C) (hc : C ≠ ∞) (T : H →L[ℝ] H) :
    Integrable (fun ω => T (X ω)) P ∧
    (∫ ω, ‖T (X ω)‖ ∂P) ≤ Real.sqrt (∫ q, ‖T (F.val q)‖^2) * Real.sqrt C.toReal := by
  have hm : Measurable (fun ω => T (X ω)) := T.continuous.measurable.comp h.meas
  have hv := h.operator T
  have hf := ENNReal.mul_ne_top (square_finite (F.map T)) hc
  have hi : Integrable (fun ω => ‖T (X ω)‖^2) P := by
    refine ⟨(hm.norm.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    exact hv.trans_lt hf.lt_top
  have hX := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hu := ENNReal.toReal_mono hf hv
  rw [ENNReal.toReal_mul] at hu
  refine ⟨hX,(l1_le_sqrt hX hi).trans ?_⟩
  rw [←Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f:=fun q => ‖T (F.val q)‖^2)
      (ae_of_all _ fun _ => sq_nonneg _) (F.map T).sq.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact Real.sqrt_le_sqrt hu


end NonlinearEW.StrongSpace
