import NonlinearEW.HilbertJoint
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Countable simultaneous observations

The topology is the ordinary product topology. A compactness argument and
uniqueness on finite cylinders retain the common driving noise in the limit.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {d : ℕ} {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]

omit [∀ n, IsProbabilityMeasure (P n)] in
lemma tight_product {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, T2Space (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)]
    {X : ∀ i, (n : ℕ) → Ω n → E i}
    (hm : ∀ i n, Measurable (X i n))
    (h : ∀ i, IsTightMeasureSet (range fun n => (P n).map (X i n))) :
    IsTightMeasureSet (range fun n => (P n).map (fun ω i => X i n ω)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK hk using fun i =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) (δ i) (hδ i)
  refine ⟨_,isCompact_pi_infinite hK,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (Measurable.of_eval (f := fun ω i => X i n ω) fun i => hm i n)
    (isCompact_pi_infinite hK).measurableSet.compl]
  have hsub : (fun ω i => X i n ω) ⁻¹' {x | ∀ i, x i ∈ K i}ᶜ ⊆
      ⋃ i, (X i n) ⁻¹' (K i)ᶜ := by
    intro ω hw
    exact mem_iUnion.mpr (not_forall.mp hw)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun i => ?_).trans hs.le))
  rw [← Measure.map_apply (hm i n) (hK i).measurableSet.compl]
  exact hk i _ (mem_range_self n)

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

def restrictVec (s : Finset ι) (x : ∀ i, E i) : PiLp 2 (fun i : s => E i) :=
  WithLp.toLp 2 (s.restrict x)

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)] in
lemma continuous_restrictVec (s : Finset ι) : Continuous (restrictVec (E := E) s) :=
  (PiLp.continuous_toLp _ _).comp s.continuous_restrict

/-- All finite subfamilies have the joint centered white-noise integral law. -/
def FamilyLaw (F : ∀ i, Input d (E i)) (μ : Measure (∀ i, E i)) : Prop :=
  ∀ s : Finset ι, WhiteLaw (Input.pi (fun i : s => F i)) (μ.map (restrictVec s))

lemma FamilyLaw.unique {F : ∀ i, Input d (E i)} {μ ν : Measure (∀ i, E i)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : FamilyLaw F μ) (hν : FamilyLaw F ν) : μ = ν := by
  apply IsProjectiveLimit.unique (P := fun s => μ.map s.restrict) (fun _ => rfl)
  intro s
  have he := congrArg (Measure.map (WithLp.ofLp (p := 2)))
    ((hν s).unique (hμ s))
  have hm : Measurable (restrictVec (E := E) s) :=
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  rwa [Measure.map_map (WithLp.measurable_ofLp _ _) hm,
    Measure.map_map (WithLp.measurable_ofLp _ _) hm] at he

variable [Countable ι] {X : ∀ i, (n : ℕ) → Ω n → E i}

theorem countable_limit (F : ∀ i, Input d (E i))
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    (hX : ∀ i n, IsIntegral (F i) (α n) (N n) (P n) (X i n)) :
    ∃ ν : ProbabilityMeasure (∀ i, E i), FamilyLaw F ν ∧
      TendstoInDistribution (fun n ω i => X i n ω) atTop id P (ν : Measure (∀ i, E i)) := by
  have hm (i n) := (hX i n).meas
  have hT := tight_product hm (fun i => tight (F i) hN ha h₂ ht (hX i))
  refine exists_limit_of_tight (fun n => Measurable.of_eval fun i => hm i n) hT
    (fun ν => FamilyLaw F ν) ?_
    (fun _ _ h₁ h₂' => ProbabilityMeasure.toMeasure_injective (h₁.unique h₂'))
  intro l _ hl ν hν s
  obtain ⟨γ,hγ,hf⟩ := joint_limit (fun i : s => F i) hN ha h₂ ht (fun i n => hX i n)
  have hf' : TendstoInDistribution (fun n ω => restrictVec s (fun i => X i n ω)) l id P
      (γ : Measure (PiLp 2 (fun i : s => E i))) :=
    ⟨hf.forall_aemeasurable,hf.aemeasurable_limit,hf.tendsto.mono_left hl⟩
  have he := tendstoInDistribution_unique _ (hν.continuous_comp (continuous_restrictVec s)) hf'
  rw [comp_id, Measure.map_id] at he
  rwa [he]

theorem exists_countable_limit (F : ∀ i, Input d (E i))
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2)) :
    ∃ (X : ∀ i, (n : ℕ) → Ω n → E i) (ν : ProbabilityMeasure (∀ i, E i)),
      (∀ i n, IsIntegral (F i) (α n) (N n) (P n) (X i n)) ∧ FamilyLaw F ν ∧
      TendstoInDistribution (fun n ω i => X i n ω) atTop id P (ν : Measure (∀ i, E i)) := by
  choose X hX using fun i n => exists_integral (F i) (hN n) (ha n) (h₂ n)
  obtain ⟨ν,hν,hlim⟩ := countable_limit F hN ha h₂ ht hX
  exact ⟨X,ν,hX,hν,hlim⟩

end NonlinearEW.Hilbert
