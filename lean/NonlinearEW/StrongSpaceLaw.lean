import NonlinearEW.StrongSpaceProduct

/-!
# Identification of all subsequential spatial limits from the joint probe theorem
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Hilbert

abbrev gaussian (g₀ : ℝ) {J : Type*} [Fintype J] [DecidableEq J] (B : J → Flat.Probe) :=
  multivariateGaussian 0 (Matrix.of fun i j =>
    Positive.variance g₀ * ∫ q, (B i).phi q * (B j).phi q)

def LimitLaw (g₀ : ℝ) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (μ : Measure (State ι κ r)) : Prop :=
  ∀ {J : Type (max u w)} [Fintype J] [DecidableEq J] (c : J → Choice ι κ),
    μ.map (Joint.vector (read ∘ c)) = gaussian g₀ (probe ht D ∘ c)

lemma LimitLaw.unique [Countable ι] [Countable κ] {μ ν : Measure (State ι κ r)}
    [IsFiniteMeasure μ] {g₀ : ℝ} {ht : ∀ i, 0 < T i}
    (hμ : LimitLaw g₀ ht D μ) (hν : LimitLaw (r:=r) g₀ ht D ν) : μ = ν := by
  classical
  exact read_measure_ext (fun {_} _ c => (hμ c).trans (hν c).symm)

lemma continuous_vector {J : Type*} [Fintype J] (c : J → Choice ι κ) :
    Continuous (Joint.vector (read (r:=r) ∘ c)) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun j => continuous_read (c j))

variable [Countable ι] [Countable κ]
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  {g₀ : ℝ} (hg₀ : g₀ ∈ Ico 0 Positive.critical)
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 g₀))

include hN ha hb hβ h hg₀ hg

theorem joint_of_probes (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (hfd : ∀ {J : Type (max u w)} [Fintype J] [DecidableEq J] (B : J → Flat.Probe),
      TendstoInDistribution (fun n => Joint.vector
        (fun j => (B j).fluctuation (N n) (α n) (β n))) atTop id P (gaussian g₀ B)) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ r) (ν : ProbabilityMeasure (State ι κ r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      LimitLaw (r:=r) g₀ ht D ν ∧ TendstoInDistribution X atTop id P (ν : Measure (State ι κ r)) := by
  choose X hX using fun n => sample_exists (hN n) (ha n) (hb n) (hβ n) hr ht D
  have hm (n) := (hX n).meas
  have hf {J : Type (max u w)} [Fintype J] [DecidableEq J] (c : J → Choice ι κ) :
      TendstoInDistribution (fun n => Joint.vector (read ∘ c) ∘ X n)
        atTop id P (gaussian g₀ (probe ht D ∘ c)) :=
    (hfd (probe ht D ∘ c)).congr
      (fun n => ((hX n).eventuallyEq (hN n) (ha n) (hβ n) c).symm) (EventuallyEq.refl ..)
  have hs (k : κ) : IsTightMeasureSet
      (range fun n => (P n).map (fun ω => (X n ω).2 k)) := by
    have hf' := hf (fun _ : PUnit.{max u w + 1} => .inr k)
    exact tight_law (hf'.continuous_comp (PiLp.continuous_apply _ _ PUnit.unit))
  have hT := state_tight hN ha hb hβ h hg₀ hg hr ht hX hs
  have sub (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop) (ν : ProbabilityMeasure (State ι κ r))
      (hν : TendstoInDistribution X l id P (ν : Measure (State ι κ r))) :
      LimitLaw (r:=r) g₀ ht D ν := by
    intro J _ _ c
    have hf' : TendstoInDistribution (fun n => Joint.vector (read ∘ c) ∘ X n)
        l id P (gaussian g₀ (probe ht D ∘ c)) :=
      ⟨(hf c).forall_aemeasurable,aemeasurable_id,(hf c).tendsto.mono_left hl⟩
    have he := tendstoInDistribution_unique _ (hν.continuous_comp (continuous_vector c)) hf'
    rwa [comp_id,Measure.map_id] at he
  obtain ⟨ν,hν,hlim⟩ := exists_limit_of_tight hm hT (fun ν => LimitLaw (r:=r) g₀ ht D ν)
    sub (fun _ _ h₁ h₂ => ProbabilityMeasure.toMeasure_injective (h₁.unique h₂))
  exact ⟨X,ν,hX,hν,hlim⟩

end NonlinearEW.StrongSpace
