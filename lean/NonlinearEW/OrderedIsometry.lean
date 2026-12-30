import NonlinearEW.OrderedBilinear

/-!
# Isometry and orthogonality on integrable square-integrable kernels

The identity has no factorial because the deterministic integral is over
a single strictly ordered simplex. The argument also proves covariance
for kernels of the same order.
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
private lemma step_second_of (hf : Domain (simplex μ (k+1) t) F)
    (h : ∀ z : Atom X, Domain (simplex μ k z.1) (slice F z) →
      (∫⁻ ω, ‖I μ k z.1 (slice F z) (N ω)‖ₑ ^ (2:ℕ) ∂P) =
        ∫⁻ p, ‖slice F z p‖ₑ ^ (2:ℕ) ∂simplex μ k z.1) :
    (∫⁻ ω, ∫⁻ z, ‖step μ k t F z (N ω)‖ₑ ^ (2:ℕ) ∂μ ∂P) =
      ∫⁻ p, ‖F p‖ₑ ^ (2:ℕ) ∂simplex μ (k+1) t := by
  have hm : Measurable (fun x : ℝ => ‖x‖ₑ ^ (2:ℕ)) := measurable_id.eNorm.pow_const _
  have hfm : Measurable (fun p => ‖F p‖ₑ ^ (2:ℕ)) := hf.meas.eNorm.pow_const _
  rw [step_mass hf.meas k t hm (by simp),simplex_step _ _ hfm]
  apply lintegral_congr_ae
  filter_upwards [hf.slice] with z hz
  exact h z hz

theorem I_second (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ k t) F) :
    (∫⁻ ω, ‖I μ k t F (N ω)‖ₑ ^ (2:ℕ) ∂P) =
      ∫⁻ p, ‖F p‖ₑ ^ (2:ℕ) ∂simplex μ k t := by
  induction k generalizing t F with
  | zero =>
    have hm : Measurable (fun p => ‖F p‖ₑ ^ (2:ℕ)) := hf.meas.eNorm.pow_const _
    rw [simplex_zero,lintegral_dirac' _ hm]
    simp
  | succ k ih =>
    have he := step_second_of (N:=N) (P:=P) hf (fun _ h => ih h)
    have hs : PredictableDomain N P μ (step μ k t F) :=
      ⟨measurable_step hf.meas,predictable_step,step_finite hN hf.meas hf.int,
        he.trans_ne hf.second⟩
    exact (lintegral_congr_ae ((I_succ_ae hN k t F).mono fun _ h =>
      congrArg (fun x : ℝ => ‖x‖ₑ ^ (2:ℕ)) h)).trans ((hs.one_step hN).2.1.trans he)

theorem I_domain (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ k t) F) :
    Domain P (fun ω => I μ k t F (N ω)) :=
  Domain.of_moments ((measurable_I hf.meas).comp N.measurable)
    (I_integrable hN hf.meas hf.int).hasFiniteIntegral.ne
    ((I_second hN hf).trans_ne hf.second)

theorem step_domain (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ (k+1) t) F) :
    PredictableDomain N P μ (step μ k t F) :=
  ⟨measurable_step hf.meas,predictable_step,step_finite hN hf.meas hf.int,
    (step_second_of hf (fun _ h => I_second hN h)).trans_ne hf.second⟩

theorem pair_step (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ (k+1) t) F)
    (hg : Domain (simplex μ (l+1) t) G) :
    (∫ ω, I μ (k+1) t F (N ω) * I μ (l+1) t G (N ω) ∂P) =
      ∫ z in past t, ∫ ω, I μ k z.1 (slice F z) (N ω) *
        I μ l z.1 (slice G z) (N ω) ∂P ∂μ := by
  have he := (step_domain hN hf).bilinear hN (step_domain hN hg)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [I_succ_ae hN k t F,I_succ_ae hN l t G] with ω h₁ h₂
    rw [h₁,h₂]
  · let g (z : Atom X) :=
      ∫ ω, step μ k t F z (N ω) * step μ l t G z (N ω) ∂P
    have hz (z : Atom X) (hz : z ∉ past t) : g z = 0 := by
      simp only [g,step_not_lt (show ¬z.1 < t from hz),zero_mul,integral_zero]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=μ) hz).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (past_meas t)] with z hzt
    simp only [g,step_lt (show z.1 < t from hzt)]

theorem covariance (hN : SatisfiesMecke N P μ)
    (hf : Domain (simplex μ k t) F) (hg : Domain (simplex μ k t) G) :
    (∫ ω, I μ k t F (N ω) * I μ k t G (N ω) ∂P) =
      ∫ p, F p * G p ∂simplex μ k t := by
  induction k generalizing F G t with
  | zero =>
    have hm : Measurable (fun p => F p * G p) := hf.meas.mul hg.meas
    rw [simplex_zero,integral_dirac' _ _ hm.stronglyMeasurable]
    simp
  | succ k ih =>
    have hm : Measurable (fun p => F p * G p) := hf.meas.mul hg.meas
    rw [pair_step hN hf hg,integral_simplex_step hm (hf.integrable_mul hg)]
    apply integral_congr_ae
    filter_upwards [hf.slice,hg.slice] with z h₁ h₂
    exact ih h₁ h₂

theorem isometry (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ k t) F) :
    (∫ ω, (I μ k t F (N ω))^2 ∂P) = ∫ p, (F p)^2 ∂simplex μ k t := by
  simp only [sq,covariance hN hf hf]

theorem orthogonal (hN : SatisfiesMecke N P μ) (hne : k ≠ l)
    (hf : Domain (simplex μ k t) F) (hg : Domain (simplex μ l t) G) :
    (∫ ω, I μ k t F (N ω) * I μ l t G (N ω) ∂P) = 0 := by
  induction k generalizing l F G t with
  | zero =>
    cases l with
    | zero => exact (hne rfl).elim
    | succ l => simp only [I_zero,integral_const_mul,I_centered hN hg.meas hg.int,mul_zero]
  | succ k ih =>
    cases l with
    | zero => simp only [I_zero,integral_mul_const,I_centered hN hf.meas hf.int,zero_mul]
    | succ l =>
      rw [pair_step hN hf hg]
      refine Eq.trans ?_ (integral_zero (μ:=μ.restrict (past t)) _ _)
      apply integral_congr_ae
      filter_upwards [hf.slice,hg.slice] with z h₁ h₂
      exact ih (fun h => hne (congrArg Nat.succ h)) h₁ h₂

end NonlinearEW.Ordered
