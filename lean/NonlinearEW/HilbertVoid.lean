import NonlinearEW.HilbertTop

/-!
# Predictable moment estimates on a void event

When the integrand vanishes on the forbidden region, the compensator is
unchanged. Conditioning here means restricting the probability measure,
without dividing by the probability of the event.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} [IsFiniteMeasure P] {N : Kernel Ω (Atom A)} [IsSFiniteKernel N]
  {μ : Measure (Atom A)} [SigmaFinite μ] {R : Set (Atom A)}

def voidEvent (N : Kernel Ω (Atom A)) (R : Set (Atom A)) := {ω | N ω R = 0}

omit [IsSFiniteKernel N] in
lemma voidEvent_meas (hR : MeasurableSet R) : MeasurableSet (voidEvent N R) :=
  (N.measurable_coe hR) (measurableSet_singleton 0)

omit [IsSFiniteKernel N] [IsFiniteMeasure P] in
lemma voidEvent_eq (hR : MeasurableSet R) :
    P.restrict (voidEvent N R) = P.withDensity (fun ω => voidInd R (N ω)) := by
  have he : (fun ω => voidInd R (N ω)) = (voidEvent N R).indicator 1 := by
    funext ω
    by_cases hw : N ω R = 0 <;> simp [voidInd,indicator,voidEvent,hw]
  rw [he,withDensity_indicator (voidEvent_meas hR),withDensity_one]

omit [IsSFiniteKernel N] [IsFiniteMeasure P] in
lemma lintegral_voidEvent (hR : MeasurableSet R) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω in voidEvent N R, f ω ∂P) = ∫⁻ ω, voidInd R (N ω) * f ω ∂P := by
  rw [← lintegral_indicator (voidEvent_meas hR)]
  exact lintegral_congr fun ω => by
    by_cases hw : N ω R = 0 <;> simp [voidInd,indicator,voidEvent,hw]

theorem Jump.void_moment (G : Jump A H) (hN : SatisfiesMecke N P μ)
    (hR : MeasurableSet R) (hz : ∀ z ∈ R, ∀ m, G.val z m = 0)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) :
    (∫⁻ ω in voidEvent N R, ‖G.compensated μ (N ω)‖ₑ^p ∂P) ≤
      4 * ∫⁻ ω in voidEvent N R, ∫⁻ z, ‖G.val z (N ω)‖ₑ^p ∂μ ∂P := by
  have hM := satisfiesMecke_withDensity_void hN hR
  rw [← voidEvent_eq hR] at hM
  have he (n) : G.compensated (μ.restrict Rᶜ) n = G.compensated μ n := by
    have hi' : Rᶜ.indicator (fun z => G.val z n) = (fun z => G.val z n) :=
      indicator_eq_self.mpr fun z h hz' => h (hz z hz' n)
    rw [Jump.compensated,Jump.compensated,centered,centered,
      ← integral_indicator hR.compl,hi']
  have hfin : (∫⁻ ω in voidEvent N R, ∫⁻ z in Rᶜ, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top hi (lintegral_mono' Measure.restrict_le_self fun _ =>
      setLIntegral_le_lintegral _ _)
  have hh := G.moment (meckeOn_of_satisfiesMecke hM _) hfin hp hp₂
  simp_rw [he] at hh
  exact hh.trans (mul_le_mul_right (lintegral_mono fun _ => setLIntegral_le_lintegral _ _) _)

end NonlinearEW.Hilbert
