import NonlinearEW.SobolevSample

/-!
# Joint local convergence of the noise, time sections and scalar probes

The index sets for times and bounded measurable probes can be any
countable types. The law is transported out of the closed compatibility
subspace into the ordinary product of local Sobolev spaces.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Combined
open NonlinearEW.White NonlinearEW.Hilbert NonlinearEW.Sobolev.Planar

variable {ι κ : Type*} {q r : ℝ}
  {T : ι → ℝ} {D : κ → Flat.Probe}

lemma unpack_injective : Injective (unpack (ι:=ι) (κ:=κ) (q:=q) (r:=r)) := by
  intro x y h
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) (Prod.ext (funext fun i =>
    Subtype.ext (funext fun j => ?_)) (funext fun k => ?_))
  · exact congrFun h (.inl j)
  · exact congrFun h (.inr (.inl (i,j)))
  · exact congrFun h (.inr (.inr k))

lemma unpack_mem (x : State ι κ q r) : unpack x ∈ compatible ι κ q r :=
  ⟨x.1.property,fun i => (x.2.1 i).property⟩

variable [Countable ι] [Countable κ]

lemma pack_law {ν : ProbabilityMeasure (compatible ι κ q r)} {hq : 3/2 < q}
    {hr : 0 < r} {ht : ∀ i, 0 < T i}
    (h : FamilyLaw (kernels hq hr ht D)
      ((ν : Measure (compatible ι κ q r)).map Subtype.val)) :
    LimitLaw hq hr ht D (ν.map pack) := by
  unfold LimitLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map continuous_unpack.measurable continuous_pack.measurable,
    show unpack ∘ pack = (Subtype.val : compatible ι κ q r → _) from funext unpack_pack]
  exact h

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Profile.Z)} [∀ n, IsSFiniteKernel (N n)]

  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
include hN ha h₂ hβ h hg

theorem limit_of_sample (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    {X : (n : ℕ) → Ω n → State ι κ q r}
    (hX : ∀ n, Sample (N n) (P n) (α n) (β n) hq ht D (X n)) :
    ∃ ν : ProbabilityMeasure (State ι κ q r), LimitLaw hq hr ht D ν ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ q r)) := by
  have hm (j n) : Measurable (fun ω => unpack (X n ω) j) :=
    (measurable_pi_apply j).comp (continuous_unpack.measurable.comp (hX n).meas)
  obtain ⟨Y,ρ,_,he,hρ,hlim⟩ := closed_compared_limit (kernels hq hr ht D) hN ha h₂ h
    closed_compatible compatible_nonempty hm
    (sample_compared hN ha h₂ hβ h hg hq hr ht D hX)
    (fun _ => ae_of_all _ fun _ => unpack_mem _)
  refine ⟨ρ.map pack,pack_law hρ,?_⟩
  have h' := hlim.continuous_comp continuous_pack
  have hxy (n) : pack ∘ Y n =ᵐ[P n] X n := by
    filter_upwards [he n] with ω hω
    exact unpack_injective ((unpack_pack (Y n ω)).trans hω)
  have hx := h'.congr hxy (EventuallyEq.refl _ _)
  refine ⟨hx.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
  simpa only [comp_id,Measure.map_id,ProbabilityMeasure.toMeasure_map] using hx.tendsto

theorem joint_limit (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ q r) (ν : ProbabilityMeasure (State ι κ q r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) hq ht D (X n)) ∧
      LimitLaw hq hr ht D ν ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ q r)) := by
  obtain ⟨X,hX⟩ := sample_exists hN ha h₂ hβ h hg hq hr ht D
  obtain ⟨ν,hν,hlim⟩ := limit_of_sample hN ha h₂ hβ h hg hq hr ht D hX
  exact ⟨X,ν,hX,hν,hlim⟩

end Combined
end NonlinearEW.Sobolev
