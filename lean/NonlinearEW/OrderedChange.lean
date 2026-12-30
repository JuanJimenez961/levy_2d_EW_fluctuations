import NonlinearEW.OrderedTransport

/-!
# Changing the time coordinate on the L² domain

This also identifies the integrals at two different upper horizons for
a kernel supported strictly below both.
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
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}
open NonlinearEW.Positive.Moment (spanCut spanCut_domain spanCut_tendsto)
open scoped RealInnerProductSpace

variable {a : ClockMap μ}

theorem Square.pull (h : Square (simplex μ k (a.clock t)) F) :
    Square (simplex μ k t) (F ∘ a.row k) := by
  refine of_finite (h.meas.comp (a.measurable_row k)) ?_
  simpa only [comp_apply] using
    (a.simplex_transport k t (h.meas.eNorm.pow_const (2:ℕ))).symm.trans_ne h.finite

theorem Domain.pull (h : Domain (simplex μ k (a.clock t)) F) :
    Domain (simplex μ k t) (F ∘ a.row k) := by
  refine of_moments (h.meas.comp (a.measurable_row k)) ?_ h.square.pull.finite
  simpa only [comp_apply] using
    (a.simplex_transport k t h.meas.eNorm).symm.trans_ne h.first

theorem Square.variable_pull (h : Square (simplex μ k (a.clock t)) F)
    (hN : SatisfiesMecke N P μ) :
    ⇑(h.variableL2 (a.mecke hN)) =ᵐ[P] ⇑(h.pull.variableL2 hN) := by
  have hi := h.span_limit (a.mecke hN)
  have hj := h.pull.domain_limit hN (fun i => (spanCut_domain h.meas h.lp i).pull)
    (fun i p => spanCut_choice i (a.row k p)) (fun p => spanCut_eventually (a.row k p))
  exact tendstoInMeasure_ae_unique
    (hi.congr (fun i => a.I_transport_ae hN k t _) EventuallyEq.rfl) hj

omit [SigmaFinite μ] in
theorem Square.earlier (h : Square (simplex μ k t) F) (hf : Inside k (past s) F) (hst : s ≤ t) :
    Square (simplex μ k s) F := by
  refine of_finite h.meas ?_
  apply Eq.trans_ne _ h.finite
  exact (earlier_lintegral (hf.of_nonzero fun _ hn hz => hn (by simp [hz])) hst).symm

omit [SigmaFinite μ] in
theorem Domain.earlier (h : Domain (simplex μ k t) F) (hf : Inside k (past s) F) (hst : s ≤ t) :
    Domain (simplex μ k s) F := by
  refine of_moments h.meas ?_ (h.square.earlier hf hst).finite
  apply Eq.trans_ne _ h.first
  exact (earlier_lintegral (hf.of_nonzero fun _ hn hz => hn (by simp [hz])) hst).symm

theorem Square.variable_earlier (h : Square (simplex μ k t) F) (hN : SatisfiesMecke N P μ)
    (hf : Inside k (past s) F) (hst : s ≤ t) :
    ⇑(h.variableL2 hN) =ᵐ[P] ⇑((h.earlier hf hst).variableL2 hN) := by
  have hi := h.span_limit hN
  have hj := (h.earlier hf hst).domain_limit hN
    (fun i => (spanCut_domain h.meas h.lp i).earlier (hf.span _ _) hst)
    spanCut_choice spanCut_eventually
  exact tendstoInMeasure_ae_unique
    (hi.congr (fun _ => ae_of_all _ fun _ => I_earlier (hf.span _ _) hst _) EventuallyEq.rfl) hj

theorem Square.same_horizon (hF : Square (simplex μ k t) F) (hG : Square (simplex μ l t) G)
    (hN : SatisfiesMecke N P μ) (h : Inside k (future s) F) (h' : Inside l (past s) G)
    (hst : s ≤ t) :
    ⇑((hF.concat (hG.earlier h' hst) h h' hst).variableL2 hN) =ᵐ[P]
      fun ω => hF.variableL2 hN ω * hG.variableL2 hN ω :=
  (hF.product (hG.earlier h' hst) hN h h' hst).trans
    (EventuallyEq.rfl.mul (hG.variable_earlier hN h' hst).symm)

end NonlinearEW.Ordered
