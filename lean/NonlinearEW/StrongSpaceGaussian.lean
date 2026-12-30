import NonlinearEW.StrongSpaceWhite

/-!
# A uniform Gaussian lower bound on each positive-probability event
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace



lemma gaussian_scaled (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)

lemma gaussian_small {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ≥0,
      gaussianReal 0 v {x | |x| < δ * Real.sqrt (v : ℝ)} < ε := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h₀ : gaussianReal 0 1 {0} < ε := by simpa using hε
  obtain ⟨U,hU,ho,hu⟩ := Set.exists_isOpen_lt_of_lt _ _ h₀
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho 0 (hU (mem_singleton _))
  refine ⟨δ,hδ,fun v => ?_⟩
  rw [← gaussian_scaled v,Measure.map_apply (by fun_prop) (by measurability)]
  refine lt_of_le_of_lt (measure_mono (Subset.trans ?_ hb)) hu
  intro x hx
  change |Real.sqrt (v : ℝ) * x| < δ * Real.sqrt (v : ℝ) at hx
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm] at hx
  simpa [Metric.mem_ball] using lt_of_mul_lt_mul_right hx (Real.sqrt_nonneg _)

/-- No independence assumptions on the event and the observation.
The constant depends only on the probability of the event. -/
lemma gaussian_restricted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set Ω} (hA : P A ≠ 0) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ∀ (Z : Ω → ℝ) (v : ℝ≥0), Measurable Z → P.map Z = gaussianReal 0 v →
        c * v ≤ ∫⁻ ω in A, ‖Z ω‖ₑ ^ 2 ∂P := by
  obtain ⟨δ,hδ,hs⟩ := gaussian_small (ENNReal.half_pos hA)
  have h₁ := ENNReal.half_pos hA
  refine ⟨(P A / 2) * ENNReal.ofReal (δ^2),by positivity,by finiteness,fun Z v hm hl => ?_⟩
  let U := Z ⁻¹' {x | |x| < δ * Real.sqrt (v : ℝ)}
  have hu : P U < P A / 2 := by
    unfold U
    rw [← Measure.map_apply hm (by measurability),hl]
    exact hs v
  have hd : P A / 2 ≤ P (A \ U) := by
    by_contra! hn
    have hh := (measure_le_inter_add_sdiff P A U).trans_lt
      (ENNReal.add_lt_add ((measure_mono inter_subset_right).trans_lt hu) hn)
    rw [ENNReal.add_halves] at hh
    exact (lt_irrefl _ hh)
  let M := ENNReal.ofReal (δ^2) * (v : ℝ≥0∞)
  calc
    _ = M * (P A / 2) := by dsimp only [M]; ac_rfl
    _ ≤ M * P (A \ U) := mul_le_mul_right hd _
    _ = ∫⁻ _ in A \ U, M ∂P := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in A \ U, ‖Z ω‖ₑ ^ 2 ∂P := by
      apply setLIntegral_mono (by fun_prop)
      intro ω hω
      have hz : δ * Real.sqrt (v : ℝ) ≤ |Z ω| := le_of_not_gt hω.2
      rw [Real.eNorm_eq_ofReal_abs,←ENNReal.ofReal_pow (abs_nonneg _)]
      unfold M
      rw [ENNReal.coe_nnreal_eq,←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_pow,Real.sq_sqrt v.coe_nonneg] using
        pow_le_pow_left₀ (by positivity) hz 2
    _ ≤ _ := lintegral_mono_set sdiff_subset


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
variable [Countable ι] [Countable κ] {g₀ : ℝ} {ht : ∀ i, 0 < T i}
  {μ : Measure (State ι κ r)}

lemma LimitLaw.marginal (hμ : LimitLaw g₀ ht D μ)
    (hg₀ : g₀ ∈ Ico 0 Positive.critical) (c : Choice ι κ) :
    μ.map (read c) = gaussianReal 0 (Positive.variance g₀ *
      ∫ q, (probe ht D c).phi q ^ 2).toNNReal := by
  let f (_ : PUnit.{max u w + 1}) := c
  have h := hμ f
  unfold gaussian at h
  rw [←weighted_gram hg₀ (probe ht D ∘ f)] at h
  have h₀ := (measurePreserving_eval_multivariateGaussian (μ:=0) (i:=PUnit.unit)
    (Joint.gram_psd (fun j => weighted g₀ ((probe ht D ∘ f) j)))).map_eq
  rw [←h,Measure.map_map (PiLp.continuous_apply _ _ _).measurable
    (continuous_vector _).measurable,weighted_gram hg₀ (probe ht D ∘ f)] at h₀
  simp only [Matrix.of_apply,←pow_two] at h₀
  exact h₀

lemma LimitLaw.restricted [IsFiniteMeasure μ] (hμ : LimitLaw g₀ ht D μ)
    (hg₀ : g₀ ∈ Ico 0 Positive.critical) {A : Set (State ι κ r)} (hA : μ A ≠ 0) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ c, C *
      (∫⁻ q, ‖(probe ht D c).phi q‖ₑ ^ 2) ≤ ∫⁻ x in A, ‖read c x‖ₑ ^ 2 ∂μ := by
  obtain ⟨a,ha,hf,hs⟩ := gaussian_restricted hA
  have hv := Positive.variance_pos hg₀
  refine ⟨a * ENNReal.ofReal (Positive.variance g₀),by positivity,by finiteness,fun c => ?_⟩
  refine le_trans (le_of_eq ?_) (hs _ _ (continuous_read c).measurable (hμ.marginal hg₀ c))
  have hi := (probe ht D c).data.o.asTest.sq
  rw [(probe ht D c).kernel] at hi
  rw [ENNReal.coe_nnreal_eq,Real.coe_toNNReal _ (mul_nonneg hv.le
    (integral_nonneg fun _ => sq_nonneg _)), ENNReal.ofReal_mul hv.le,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),mul_assoc]
  simp only [Real.eNorm_eq_ofReal_abs,←ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

end NonlinearEW.StrongSpace
