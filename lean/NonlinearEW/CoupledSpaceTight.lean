import NonlinearEW.CoupledSpaceVectors

/-!
# Joint tightness from marginal convergence in Polish spaces
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Coupled

variable {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
  {P : (n : ℕ) → Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]

lemma tight_polish {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] {X : (n : ℕ) → Ωn n → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (h : TendstoInDistribution X atTop id P μ) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hh := h.tendsto.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  refine (isTightMeasureSet_of_isCompact_closure hh).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_range_self n,rfl⟩

/-- The marginals may be dependent and the samples may live on
different probability spaces in different rows. -/
lemma tight_pair {E F H : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [PolishSpace F]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    {X : (n : ℕ) → Ωn n → E} {Y : (n : ℕ) → Ωn n → F}
    {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hx : TendstoInDistribution X atTop id P μ)
    (hy : TendstoInDistribution Y atTop id P ν)
    (f : E × F → H) (hf : Continuous f) :
    (∀ n, Measurable fun ω => f (X n ω,Y n ω)) ∧
    IsTightMeasureSet (range fun n => (P n).map (fun ω => f (X n ω,Y n ω))) := by
  let Z (n : ℕ) (ω : Ωn n) := (X n ω,Y n ω)
  have hm (n) : Measurable (Z n) := (hX n).prodMk (hY n)
  have ht : IsTightMeasureSet (range fun n => (P n).map (Z n)) := by
    apply IsTightMeasureSet.prodMk
    · refine (tight_polish hx).subset ?_
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(Measure.map_map measurable_fst (hm n)).symm⟩
    · refine (tight_polish hy).subset ?_
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(Measure.map_map measurable_snd (hm n)).symm⟩
  refine ⟨fun n => hf.measurable.comp (hm n),(ht.map hf).subset ?_⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_range_self n,Measure.map_map hf.measurable (hm n)⟩

end NonlinearEW.Coupled
