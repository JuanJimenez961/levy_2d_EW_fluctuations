import NonlinearEW.StableRaw
import NonlinearEW.MeckeMoment

/-! Identification on the same sample, including the compensating integral. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration StablePAM.CompensatedCompletion
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete] {α : ℝ}
  {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity d α))
  (ha : 1 < α) (hb : α < 2)
  {R : MarkField d Ω} {G : Raw d → Measure (Raw d) → ℝ}

def agrees (N : Kernel Ω (Raw d)) (R : MarkField d Ω) (G : Raw d → Measure (Raw d) → ℝ)
    (ω : Ω) := ∀ z, R ω (pack d z) = G z (N ω)

def supported (G : Raw d → Measure (Raw d) → ℝ) :=
  ∀ z ∉ positive d, ∀ m, G z m = 0

theorem centered_eq (hz : supported G) {ω : Ω} (he : agrees N R G ω) :
    (basis hN ha hb).centered R ω = compInt G (intensity d α) (N ω) := by
  change (∫ v, R ω v ∂((N ω).restrict (positive d)).map (pack d)) -
      (∫ v, R ω v ∂(base d).prod (levyMeasure α)) = _
  rw [integral_map_equiv,← (pack_preserving d α).integral_comp
    (pack d).measurableEmbedding]
  simp_rw [show ∀ z, R ω (pack d z) = G z (N ω) from he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z h (N ω)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z h (N ω))]
  rfl

theorem finite_of_agrees (he : ∀ᵐ ω ∂P, agrees N R G ω)
    (hf : (∫⁻ ω, ∫⁻ v, ‖G v (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞) :
    finite (basis hN ha hb) R := by
  refine ne_top_of_le_ne_top hf (lintegral_mono_ae ?_)
  filter_upwards [he] with ω hw
  change (∫⁻ v, ‖R ω v‖ₑ ∂(base d).prod (levyMeasure α)) ≤ _
  rw [← (pack_preserving d α).lintegral_comp_emb (pack d).measurableEmbedding]
  simp_rw [show ∀ z, R ω (pack d z) = G z (N ω) from hw]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- Two constructions of a compensated Lᵖ integral coincide almost surely.
Configuration predictability is used for the Mecke completion. The
amplitude truncations on the filtered space agree term by term. -/
theorem compensated_eq (hz : supported G) (he : ∀ᵐ ω ∂P, agrees N R G ω)
    (hm : Measurable (uncurry G)) (hp : IsPredictableFun G) {p : ℝ}
    (hg : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂intensity d α ∂P) ≠ ∞)
    (h₁ : 1 < p) (h₂ : p < 2) {J Y : Ω → ℝ}
    (hJ : IsCompensatedLpIntegral N P (intensity d α) p G J)
    (hY : TendstoInMeasure P
      (fun n => (basis hN ha hb).centered (retain R n)) atTop Y) :
    J =ᵐ[P] Y := by
  have ht := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans h₁)).ne' ENNReal.ofReal_ne_top
    (retained_lp (meckeOn_of_satisfiesMecke hN univ) hm hp hg h₁ h₂ hJ)
  refine tendstoInMeasure_ae_unique ht (hY.congr (fun j => ?_) EventuallyEq.rfl)
  filter_upwards [he] with ω hw
  apply centered_eq hN ha hb
  · intro z h m
    rw [retained_eq,hz z h]
    simp [LevyIntegration.above]
  · intro z
    rw [retained_eq]
    exact congrArg (LevyIntegration.above j) (hw z)

theorem inv_right : Tendsto invLevel atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_invLevel
    (Eventually.of_forall invLevel_pos)

end NonlinearEW.Transport
