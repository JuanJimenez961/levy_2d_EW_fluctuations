import NonlinearEW.IsoWhite

/-! A configuration kernel with values finite on a fixed exhaustion. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Configuration

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {P : Measure A}
    {μ : Measure S} {N : Kernel A S}

/-- A finite total mass in each sample suffices even if the masses are unbounded. -/
lemma finite_each (h : ∀ a, N a univ ≠ ∞) : IsSFiniteKernel N := by
  classical
  let D (n : ℕ) := {a | N a univ ≤ (n:ℝ≥0∞)}
  have hm (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp N.measurable)
      measurable_const
  let K (n : ℕ) := Kernel.piecewise (MeasurableSet.disjointed hm n) N 0
  have hf (n : ℕ) : IsFiniteKernel (K n) := by
    refine ⟨n, by simp, fun a => ?_⟩
    simp only [K,Kernel.piecewise_apply]
    split_ifs with ha
    · exact disjointed_subset D n ha
    · simp
  have he : Kernel.sum K = N := by
    ext a s hs
    obtain ⟨n,hn⟩ : ∃ n, a ∈ disjointed D n := by
      rw [←mem_iUnion,iUnion_disjointed,mem_iUnion]
      exact (ENNReal.exists_nat_gt (h a)).imp (fun _ hi => hi.le)
    rw [Kernel.sum_apply' _ _ hs,tsum_eq_single n]
    · simp [K,Kernel.piecewise_apply,hn]
    · intro k hk
      have hne : a ∉ disjointed D k :=
        disjoint_left.mp (disjoint_disjointed D (Ne.symm hk)) hn
      simp [K, Kernel.piecewise_apply,hne]
  rw [←he]
  exact Kernel.isSFiniteKernel_sum_of_denumerable (fun n => by
    have := hf n
    infer_instance)

/-- A common measurable exhaustion with samplewise finite mass gives
an s-finite kernel. -/
lemma finite_on_cover (B : ℕ → Set S) (hB : ∀ n, MeasurableSet (B n))
    (hu : ⋃ n, B n = univ) (hf : ∀ a n, N a (B n) ≠ ∞) : IsSFiniteKernel N := by
  let K (n : ℕ) := N.restrict (MeasurableSet.disjointed hB n)
  have he : Kernel.sum K = N := by
    ext a s hs
    rw [Kernel.sum_apply' _ _ hs]
    simp only [K,Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion_apply (disjoint_disjointed B)
      (MeasurableSet.disjointed hB) hs, iUnion_disjointed,hu,Measure.restrict_univ]
  rw [←he]
  refine Kernel.isSFiniteKernel_sum_of_denumerable fun n => finite_each fun a => ?_
  rw [show K n a = (N a).restrict (disjointed B n) from rfl,
    Measure.restrict_apply_univ]
  exact ne_top_of_le_ne_top (hf a n) (measure_mono (disjointed_subset B n))

variable (μ) [SigmaFinite μ]

def good : Set (Measure S) := {m | ∀ i, m (spanningSets μ i) ≠ ∞}

lemma good_meas : MeasurableSet (good μ) := by
  simp only [good,ofPred_forall]
  exact MeasurableSet.iInter (fun i =>
    (Measure.measurable_coe (measurableSet_spanningSets μ i))
      (measurableSet_singleton (∞ : ℝ≥0∞)).compl)

open Classical in
def count : Kernel (Measure S) S :=
  Kernel.piecewise (good_meas μ) ⟨id,measurable_id⟩ 0

lemma count_apply (m : Measure S) [Decidable (m ∈ good μ)] :
    count μ m = if m ∈ good μ then m else 0 := by
  simp only [count,Kernel.piecewise_apply]
  split_ifs <;> rfl

instance : IsSFiniteKernel (count μ) := by
  classical
  refine finite_on_cover (spanningSets μ) (measurableSet_spanningSets μ)
    (iUnion_spanningSets μ) ?_
  intro m n
  rw [count_apply]
  split_ifs with hm
  · exact hm n
  · simp

end NonlinearEW.Configuration
