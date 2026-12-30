import NonlinearEW.ExpansionMixedLimit

/-! A uniform expansion for the equation with an upper mark cutoff only. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)

lemma Approximation.unique {P : Measure Ω} {V : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (h : Approximation P V X) (h' : Approximation P V Y) : X =ᵐ[P] Y :=
  tendstoInMeasure_ae_unique h.in_measure h'.in_measure

/-- The compensated first integral on 0 < z ≤ b, defined in L². -/
def linear (P : Measure Ω) (N : Kernel Ω Z) (α b : ℝ) :=
  Classical.epsilon (Approximation P (linearSequence D N α b))

/-- The compensated second integral with the time-gap condition, defined in L². -/
def second (P : Measure Ω) (N : Kernel Ω Z) (α β b δ : ℝ) :=
  Classical.epsilon (Approximation P (secondSequence D N α β b δ))

include hN hα h₂ in
theorem linear_spec (hb : 0 < b) :
    Approximation P (linearSequence D N α b) (linear D P N α b) :=
  Classical.epsilon_spec (linear_limit D hN hα h₂ hb)

include hN hα h₂ hβ hM hlim hδ hd hmax in
theorem second_spec (hb : 0 < b) :
    Approximation P (secondSequence D N α β b δ) (second D P N α β b δ) :=
  Classical.epsilon_spec (second_limit D hN hα h₂ hβ hM hlim hδ hd hmax hb)

def discrepancy (P : Measure Ω) (N : Kernel Ω Z) (α β b δ : ℝ) (f d e : ℝ → ℝ) :=
  error P f d e (truncated D N α β b) (linear D P N α b) (second D P N α β b δ)

include hN hα h₂ hβ hM hlim hδ hd hmax in
theorem fixed_estimate (hb : 0 < b) (hc : cost α β (mid α) D.t ≤ 1/4)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {f d e k : ℝ → ℝ} (h : Smooth f d e C) (hf : ∀ x, |f x| ≤ C) (h' : Smooth d e k C) :
    t * |discrepancy D P N α β b δ f d e| ≤
      bandError D M C t δ (cost α β (mid α) D.t) (fluctScale α β) := by
  have hY := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (observed_limit D hN hα h₂ hβ hb)
  obtain ⟨r,A,_,H⟩ := common hY (linear_spec D hN hα h₂ hb)
    (second_spec D hN hα h₂ hβ hM hlim hδ hd hmax hb)
  have hlim' := H.error_limit (fun n => Y_meas D α β _ _)
    (fun n => J_meas D α _ _) (fun n => double_meas α (kept_meas D α β _ b δ)) h hf
  exact le_of_tendsto' (hlim'.abs.const_mul t) fun n =>
    band_estimate D hN hα h₂ hβ (Cutoff.level_pos hb (r n)) (Cutoff.level_le hb.le (r n))
      hM hlim hδ hd hmax hc ht ht' h hf h'

end NonlinearEW.Sharp.Expansion
