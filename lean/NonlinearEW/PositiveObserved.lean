import NonlinearEW.PositiveProbeRate

/-!
# Quantitative scalar and joint projection estimates for flat data
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}


def amplitude (d : ι → Flat.Probe) (c : ι → ℝ) :=
  combinedBound (fun i => (d i).bound) c

def sliceCap (d : ι → Flat.Probe) (c : ι → ℝ) :=
  amplitude d c * combinedBound (fun i => probeMass (d i)) c

def combinedEnergy (d : ι → Flat.Probe) (c : ι → ℝ) :=
  (Joint.combined (fun i => (d i).data.o.asTest) c).variance

theorem combined_energy (d : ι → Flat.Probe) (c : ι → ℝ) (ht : ∀ i, (d i).t ≤ T) :
    area (assembly (fun i => (d i).phi) c) 0 T = (combinedEnergy d c : ℝ) := by
  rw [(Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c).area]
  change _ = ∫ q, (Joint.combo (fun i => (d i).data.o.asTest) c q)^2
  simp only [Joint.combo,assembly,Flat.Probe.kernel]

def observationRate (x : Mesh q A D E) (G ρ M T K c₀ : ℝ) (d : ι → Flat.Probe)
    (c : ι → ℝ) (τ : ℝ) :=
  combinedBound (fun i => probeCost G ρ T D c₀ (d i)) c * smallScale τ +
    ((1+Stein.m 1) * x.dev G ρ M T K (sliceCap d c) * Real.sqrt (smallScale τ) +
      normalConstant * costFactor G ρ T (amplitude d c) (sliceCap d c) c₀ * τ^E)

theorem Ready.alpha (r : Ready x α β κ L T G ρ K c₀) : 1 < α := by
  linarith [r.tuned.region.small]

theorem observed_normal (r : Ready x α β κ L T G ρ K c₀)
    (hN : SatisfiesMecke N P (intensity 2 α)) (d : ι → Flat.Probe) (c : ι → ℝ)
    (ht : ∀ i, (d i).t ≤ T) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (observed d c N α β ω) ∂P) -
      target (Real.sqrt (variance κ * (combinedEnergy d c : ℝ))) f| ≤
      observationRate x G ρ (β*L) T K c₀ d c (2-α) := by
  have g := (Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c).control
  have hu := (lip_diff (observed_int d c hN r.alpha r.setup.upper r.setup.beta)
    (scaled_int hN r.setup g r.tuned.region) hf).trans (observed_error r hN d c ht)
  rw [← combined_energy d c ht]
  exact (abs_sub_le _ _ _).trans (add_le_add hu (scaled_normal hN r.setup g r.tuned hf))

theorem observationRate_tendsto (x : Mesh q A D E) (G ρ M T K c₀ : ℝ)
    (d : ι → Flat.Probe) (c : ι → ℝ) :
    Tendsto (observationRate x G ρ M T K c₀ d c) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun τ : ℝ => τ^E) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow x.e.ne'] using ht.rpow_const (p := E) (Or.inr x.e.le)
  have hl := smallScale_tendsto
  have hg := hl.sqrt
  rw [sqrt_zero] at hg
  unfold observationRate
  simpa only [mul_zero,add_zero] using
    (hl.const_mul (combinedBound (fun i => probeCost G ρ T D c₀ (d i)) c)).add
      ((hg.const_mul ((1+Stein.m 1)*x.dev G ρ M T K (sliceCap d c))).add
        (h.const_mul (normalConstant * costFactor G ρ T (amplitude d c) (sliceCap d c) c₀)))

end NonlinearEW.Positive
