import NonlinearEW.OrderedIntegral

/-!
# First moment and centering of the ordered integral

The L¹ bound costs a factor two per compensated integration and needs
no second moment. It applies in particular to singular heat chains.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}

omit [IsSFiniteKernel N] in
theorem step_mass (hF : Measurable F) (k : ℕ) (t : ℝ)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) (h₀ : ψ 0 = 0) :
    (∫⁻ ω, ∫⁻ z, ψ (step μ k t F z (N ω)) ∂μ ∂P) =
      ∫⁻ z in past t, ∫⁻ ω, ψ (I μ k z.1 (slice F z) (N ω)) ∂P ∂μ := by
  have hm : Measurable (uncurry fun ω z => ψ (step μ k t F z (N ω))) :=
    hψ.comp ((measurable_comp_kernel (N:=N) (measurable_step hF)).comp measurable_swap)
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_indicator (past_meas t)]
  apply lintegral_congr
  intro z
  by_cases hz : z.1 < t
  · rw [indicator_of_mem (show z ∈ past t from hz)]
    simp only [step_lt hz]
  · rw [indicator_of_notMem (show z ∉ past t from hz)]
    simp only [step_not_lt hz,h₀,lintegral_zero]

omit [IsSFiniteKernel N] in
private lemma step_bound (hF : Measurable F)
    (h : ∀ z : Atom X, (∫⁻ ω, ‖I μ k z.1 (slice F z) (N ω)‖ₑ ∂P) ≤
      2^k * ∫⁻ p, ‖slice F z p‖ₑ ∂simplex μ k z.1) (t : ℝ) :
    (∫⁻ ω, ∫⁻ z, ‖step μ k t F z (N ω)‖ₑ ∂μ ∂P) ≤
      2^k * ∫⁻ p, ‖F p‖ₑ ∂simplex μ (k+1) t := by
  rw [step_mass hF k t (ψ:=fun x => ‖x‖ₑ) measurable_id.eNorm (eNorm_zero (E:=ℝ)),simplex_step _ _ hF.eNorm,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  exact lintegral_mono h

theorem I_first (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ) (hF : Measurable F) :
    (∫⁻ ω, ‖I μ k t F (N ω)‖ₑ ∂P) ≤
      2^k * ∫⁻ p, ‖F p‖ₑ ∂simplex μ k t := by
  induction k generalizing t F with
  | zero =>
    simp only [I_zero,lintegral_const,measure_univ,mul_one,pow_zero,one_mul,simplex_zero,
      lintegral_dirac' _ hF.eNorm]
    exact le_rfl
  | succ k ih =>
    have he := lintegral_congr_ae ((I_succ_ae hN k t F).mono fun _ h =>
      congrArg (fun x : ℝ => ‖x‖ₑ) h)
    rw [he,pow_succ',mul_assoc]
    refine (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
      (measurable_step hF) (by simp) predictable_step).trans (mul_le_mul' le_rfl ?_)
    exact step_bound hF (fun z => ih _ (measurable_slice hF z)) t

theorem step_first (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ) (hF : Measurable F) :
    (∫⁻ ω, ∫⁻ z, ‖step μ k t F z (N ω)‖ₑ ∂μ ∂P) ≤
      2^k * ∫⁻ p, ‖F p‖ₑ ∂simplex μ (k+1) t :=
  step_bound hF (fun z => I_first hN _ _ (measurable_slice hF z)) t

theorem step_finite (hN : SatisfiesMecke N P μ) (hF : Measurable F)
    (hi : Integrable F (simplex μ (k+1) t)) :
    (∫⁻ ω, ∫⁻ z, ‖step μ k t F z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    hi.hasFiniteIntegral.ne) (step_first hN k t hF)

theorem I_integrable (hN : SatisfiesMecke N P μ) (hF : Measurable F)
    (hi : Integrable F (simplex μ k t)) : Integrable (fun ω => I μ k t F (N ω)) P :=
  ⟨((measurable_I hF).comp N.measurable).aestronglyMeasurable,
    (I_first hN k t hF).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) hi.hasFiniteIntegral)⟩

theorem I_centered (hN : SatisfiesMecke N P μ) (hF : Measurable F)
    (hi : Integrable F (simplex μ (k+1) t)) :
    (∫ ω, I μ (k+1) t F (N ω) ∂P) = 0 :=
  (integral_congr_ae (I_succ_ae hN k t F)).trans
    (integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ) (measurable_step hF)
      (by simp) predictable_step (step_finite hN hF hi))

end NonlinearEW.Ordered
