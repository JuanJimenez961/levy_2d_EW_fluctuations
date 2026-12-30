import NonlinearEW.CoupledSpaceSplit

/-!
# Convergence of the continuous mixed spatial and noise evaluations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Coupled

open NonlinearEW.StrongSpace
open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
variable {q : ℝ}

/-- Limiting coordinate process on the two independent canonical
white-noise spaces. The first white noise also drives each output. -/
def mixed (g₀ : ℝ) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    Combined.Choice ι κ → Ω → ℝ
  | .inl ψ => W (noiseTest ψ)
  | .inr c => output g₀ (probe ht D c)

lemma mixed_meas (g₀ : ℝ) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (c : Combined.Choice ι κ) : Measurable (mixed g₀ ht D c) := by
  rcases c with ψ|c
  · exact W_meas _
  · exact output_meas _ _

lemma mixed_vector_continuous (hq : 3/2 < q) (hr : 0 < r)
    {J : Type*} [Fintype J] (c : J → Combined.Choice ι κ) :
    Continuous (Joint.vector (jointRead (r:=r) (q:=q) ∘ c)) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun j => continuous_jointRead hq hr (c j))

variable {α β : ℕ → ℝ} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
  {P : (n : ℕ) → Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ωn n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  {g₀ : ℝ}

lemma FiniteLimit.projections (hf : FiniteLimit α β N P g₀)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hβ : ∀ n, 0 < β n)
    {hq : 3/2 < q} (hr : 0 < r) {ht : ∀ i, 0 < T i}
    {X : (n : ℕ) → Ωn n → NoiseState q} {Y : (n : ℕ) → Ωn n → State ι κ r}
    (hX : ∀ n, NoiseSample (N n) (P n) (α n) hq (X n))
    (hY : ∀ n, Sample (N n) (P n) (α n) (β n) ht D (Y n))
    {J : Type*} [Fintype J] (c : J → Combined.Choice ι κ) :
    TendstoInDistribution (fun n => Joint.vector (jointRead ∘ c) ∘
      (fun ω => (X n ω,distributions hr.le (Y n ω)))) atTop
      (Joint.vector (mixed g₀ ht D ∘ c)) P probability := by
  let Z (n : ℕ) (i : Combined.Choice ι κ) (ω : Ωn n) :=
    jointRead i (X n ω,distributions hr.le (Y n ω))
  refine split_limit Z (mixed g₀ ht D) ?_ c
  intro m k a b
  have hG (i : Fin m) : Transport.future (noiseTest (a i)) :=
    Combined.kernel_future ht D (.inl (a i))
  have hh := hf (fun i => noiseTest (a i)) hG (probe ht D ∘ b)
    (fun i n => noiseRead (a i) ∘ X n) (fun i n => (hX n).tested (a i))
  refine hh.congr ?_ ?_
  · intro n
    filter_upwards [(hY n).eventuallyEq (hN n) (ha n) (hβ n) b] with ω hω
    ext j
    rcases j with i|j
    · rfl
    · change (probe ht D (b j)).fluctuation (N n) (α n) (β n) ω =
        (evaluate (b j) ∘ distributions hr.le) (Y n ω)
      rw [evaluate_distributions]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v j) hω.symm
  · exact ae_of_all _ fun ω => by
      ext j
      rcases j with i|j <;> rfl

end NonlinearEW.Coupled
