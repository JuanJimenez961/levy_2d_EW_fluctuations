import NonlinearEW.ThresholdSubsequence

/-! Transfer of the pointwise escape criterion to tightness of the measured spatial integral. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Threshold
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator


open NonlinearEW.Thinning
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))


variable (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < Compensator.mass D)
    (hc : subcriticalLaws P N α)
    (hl : sublimits D (fun n => g (α n) (strength (α n) (β n)))
      (fun n => law D (P n) (N n) (α n) (β n)))

lemma law_iff {v : ℝ≥0} :
    Tendsto (fun n => law D (P n) (N n) (α n) (β n)) atTop (𝓝 (normal v)) ↔
    TendstoInDistribution (fun n => D.fluctuation (N n) (α n) (β n))
      atTop id P (gaussianReal 0 v) := by
  have he : (⟨(gaussianReal 0 v).map (id : ℝ → ℝ),
    (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr
      inferInstance⟩ : ProbabilityMeasure ℝ) = normal v := Subtype.ext Measure.map_id
  constructor
  · intro h
    refine ⟨fun n => (tested_meas D).aemeasurable,measurable_id.aemeasurable,?_⟩
    rw [he]
    exact h
  · intro h
    have ht := h.tendsto
    rw [he] at ht
    exact ht

include hN hα hβ in
lemma law_mild_iff {v : ℝ≥0} :
    Tendsto (fun n => law D (P n) (N n) (α n) (β n)) atTop (𝓝 (normal v)) ↔
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 v) := by
  rw [law_iff]
  have he := fun n => Flat.tested_mild_eq D (hN n) (hα n) (hβ n).le
  exact ⟨fun h => h.congr he (EventuallyEq.rfl), fun h =>
    h.congr (fun n => (he n).symm) (EventuallyEq.rfl)⟩

include hc in
lemma point_subseq (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    subcriticalLaws (fun n => P (φ n)) (fun n => N (φ n)) (α ∘ φ) := by
  intro v hv q hq
  have h := hc v hv q hq
  exact ⟨fun n => h.forall_aemeasurable (φ n),h.aemeasurable_limit,h.tendsto.comp hφ⟩

include hN hα h₂ hβ ht hc hn hμ in
lemma below_of_tight (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))
    (h : IsTightMeasureSet (laws (fun n => law D (P n) (N n) (α n) (β n)))) :
    below (fun n => g (α n) (strength (α n) (β n))) := by
  by_contra hb
  obtain ⟨φ,hφ,hg⟩ := high_subseq hb
  apply not_tight_of_escape (φ:=φ) _ h
  intro r hr
  have h' := escape_of_laws (fun n => hN (φ n)) (fun n => hα (φ n)) (fun n => h₂ (φ n))
    (fun n => hβ (φ n)) (ht.comp hφ) (hs.comp hφ) (point_subseq hc φ hφ) hg D hn hμ hr
  simp_rw [real_ball D (P:=P) (N:=N) (α:=α) (β:=β)]
  exact h'

lemma law_mild_range (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (hβ : ∀ n, 0 < β n) :
    range (fun n => (P n).map (Flat.mildObservation D (N n) (α n) (β n))) =
      laws (fun n => law D (P n) (N n) (α n) (β n)) := by
  unfold laws
  exact congrArg range (funext fun n => Flat.tested_mild_law D (hN n) (hα n) (hβ n).le)

end NonlinearEW.Threshold
