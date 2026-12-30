import NonlinearEW.CoupledSpaceTight
import NonlinearEW.CoupledSpaceProjection

/-!
# Identification of the joint limit by its finite projections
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

variable [Countable ι] [Countable κ]
  {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
  {P : (n : ℕ) → Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]

theorem space_of_tight (hq : 3/2 < q) (hr : 0 < r) {g₀ : ℝ} {ht : ∀ i, 0 < T i}
    {X : (n : ℕ) → Ωn n → JointState ι κ q r}
    (hm : ∀ n, Measurable (X n))
    (hT : IsTightMeasureSet (range fun n => (P n).map (X n)))
    (hf : ∀ {J : Type (max u w)} [Fintype J] (c : J → Combined.Choice ι κ),
      TendstoInDistribution (fun n => Joint.vector (jointRead ∘ c) ∘ X n) atTop
        (Joint.vector (mixed g₀ ht D ∘ c)) P probability) :
    ∃ Y : Ω → JointState ι κ q r, Measurable Y ∧
      (∀ c, jointRead c ∘ Y =ᵐ[probability] mixed g₀ ht D c) ∧
      TendstoInDistribution X atTop Y P probability := by
  let := joint_polish (ι:=ι) (κ:=κ) hq hr
  let law (ν : ProbabilityMeasure (JointState ι κ q r)) :=
    ∀ {J : Type (max u w)} [Fintype J] (c : J → Combined.Choice ι κ),
      (ν : Measure (JointState ι κ q r)).map (Joint.vector (jointRead ∘ c)) =
        probability.map (Joint.vector (mixed g₀ ht D ∘ c))
  have sub (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop) (ν : ProbabilityMeasure (JointState ι κ q r))
      (hν : TendstoInDistribution X l id P (ν : Measure (JointState ι κ q r))) : law ν := by
    intro J _ c
    have hf' : TendstoInDistribution (fun n => Joint.vector (jointRead ∘ c) ∘ X n)
        l (Joint.vector (mixed g₀ ht D ∘ c)) P probability :=
      ⟨(hf c).forall_aemeasurable,(hf c).2,(hf c).tendsto.mono_left hl⟩
    have he := tendstoInDistribution_unique _
      (hν.continuous_comp (mixed_vector_continuous hq hr c)) hf'
    rwa [comp_id] at he
  have unique (ν ν' : ProbabilityMeasure (JointState ι κ q r)) (hν : law ν) (hν' : law ν') :
      ν = ν' :=
    ProbabilityMeasure.toMeasure_injective (joint_measure_ext hq hr
      fun {_} _ c => (hν c).trans (hν' c).symm)
  obtain ⟨ν,hν,hlim⟩ := Hilbert.exists_limit_of_tight hm hT law sub unique
  obtain ⟨Y,hY,hy,he⟩ := realize (ν:=ν) (P':=probability) jointRead (continuous_jointRead hq hr)
    (jointRead_ext hr.le) (mixed g₀ ht D) (mixed_meas g₀ ht D) hν
  exact ⟨Y,hY,he,weak_of_law hlim hY hy⟩

end NonlinearEW.Coupled
