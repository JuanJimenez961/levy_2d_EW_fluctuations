import NonlinearEW.StrongSpaceSample
import NonlinearEW.StrongSpaceFieldLimit

/-!
# Countable joint tightness across times, windows and probes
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
variable {t : ℝ}

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  {g₀ : ℝ} (hg₀ : g₀ ∈ Ico 0 Positive.critical)
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 g₀))

include hN ha hb hβ h hg₀ hg

lemma local_tight (hr : 0 < r) (ht : 0 < t)
    {X : (n : ℕ) → Ω n → Local Space2 (-r)}
    (hX : ∀ n, LocalVersion (P n) (mild (N n) (α n) (β n) ht) (X n)) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  have hT (j : ℕ) : IsTightMeasureSet
      (range fun n => (P n).map (fun ω => (X n ω).val j)) := by
    rcases hg₀.1.eq_or_lt with he|hp
    · subst g₀
      obtain ⟨Y,ν,hY,_,hl⟩ := local_mild_limit hN ha hb hβ h hg hr ht
      have hy := hl.continuous_comp ((continuous_apply j).comp continuous_subtype_val)
      exact tight_law (hy.congr (fun n => ((hY n).window j).unique ((hX n).window j))
        (EventuallyEq.refl ..))
    exact field_tight hN ha hb hβ h ⟨hp,hg₀.2⟩ hg hr ht (fun n => (hX n).window j)
  have hT' := tight_product (fun j n => ((hX n).window j).meas) hT
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT' ⊢
  intro ε hε
  obtain ⟨K,hK,hk⟩ := hT' ε hε
  have hc := (localSet_closed _).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  refine ⟨_,hc,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (hX n).meas hc.measurableSet.compl]
  have hh := hk _ (mem_range_self n)
  rw [Measure.map_apply (Measurable.of_eval fun j => ((hX n).window j).meas)
    hK.measurableSet.compl] at hh
  exact hh

variable [Countable ι] [Countable κ]

lemma state_tight (hr : 0 < r) (ht : ∀ i, 0 < T i) {X : (n : ℕ) → Ω n → State ι κ r}
    (hX : ∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n))
    (hS : ∀ k, IsTightMeasureSet (range fun n => (P n).map (fun ω => (X n ω).2 k))) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  apply IsTightMeasureSet.prodMk
  · have hT := tight_product (fun i n => ((hX n).field i).meas)
      (fun i => local_tight hN ha hb hβ h hg₀ hg hr (ht i) (fun n => (hX n).field i))
    refine hT.subset ?_
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(Measure.fst_map_prodMk (hX n).meas.fst (hX n).meas.snd).symm⟩
  have hT := tight_product
    (fun k n => (measurable_pi_apply k).comp (hX n).meas.snd) hS
  refine hT.subset ?_
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact ⟨n,(Measure.snd_map_prodMk (hX n).meas.fst (hX n).meas.snd).symm⟩

end NonlinearEW.StrongSpace
