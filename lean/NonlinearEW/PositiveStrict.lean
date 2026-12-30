import NonlinearEW.PositiveSpatialTrace
import NonlinearEW.PositiveTreeHeat

/-!
# The strict restriction and the kernel on a time interval

The order is `n+1`. Its `n` inner gaps are all charged. Time is
decreasing and the end factor at the latest vertex is signed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

def innerGap (u : Row) : Row := fun i => u i - u (i+1)

@[fun_prop] theorem innerGap_meas : Measurable innerGap :=
  Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_pi_apply (i+1))

def offsets (τ M a : ℝ) (v : Row) : Row := fun i => vertical τ M (v i) - a

@[fun_prop] theorem offsets_meas (τ M a : ℝ) : Measurable (offsets τ M a) := by
  unfold offsets vertical
  fun_prop

def marginPath (τ M b : ℝ) (δ v : Row) : Path :=
  push (0,vertical τ M (v 0) - 2*b)
    (zipRow (offsets τ 1 b δ) (rest (offsets τ M (2*b) v)))

@[fun_prop] theorem marginPath_meas {D : Type} [MeasurableSpace D] (τ M b : ℝ)
    {δ v : D → Row} (hδ : Measurable δ) (hv : Measurable v) :
    Measurable fun q => marginPath τ M b (δ q) (v q) := by
  unfold marginPath vertical
  fun_prop

structure StrictAt (n : ℕ) (τ M b : ℝ) (δ v : Row) : Prop where
  gaps : ∀ i < n, δ i ∈ Ioc 0 (fromLog τ 1 b)
  sizes : ∀ i < n+1, 2*b ≤ vertical τ M (v i)
  valid : 0 ≤ best n (marginPath τ M b δ v)

abbrev Strict (n : ℕ) (τ M b : ℝ) (u v : Row) := StrictAt n τ M b (innerGap u) v

theorem measurableSet_strictAt {D : Type} [MeasurableSpace D]
    (n : ℕ) (τ M b : ℝ) {δ v : D → Row} (hδ : Measurable δ) (hv : Measurable v) :
    MeasurableSet {q | StrictAt n τ M b (δ q) (v q)} := by
  have he : {q | StrictAt n τ M b (δ q) (v q)} =
      {q | ∀ i < n, δ q i ∈ Ioc 0 (fromLog τ 1 b)} ∩
      ({q | ∀ i < n+1, 2*b ≤ vertical τ M (v q i)} ∩
        {q | 0 ≤ best n (marginPath τ M b (δ q) (v q))}) :=
    Set.ext fun _ => ⟨fun h => ⟨h.gaps,h.sizes,h.valid⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i).comp hδ) measurableSet_Ioc
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (by unfold vertical; fun_prop)
  · exact measurableSet_le measurable_const (by fun_prop)

def withinCell (k : ℕ) (l r : ℝ) (u : Row) : Prop := ∀ i < k, u i ∈ Ioo l r

def retained (n : ℕ) (τ M b l r : ℝ) (u v : Row) : Prop :=
  withinCell (n+1) l r u ∧ Strict n τ M b u v

theorem measurableSet_retained {D : Type} [MeasurableSpace D]
    (n : ℕ) (τ M b l r : ℝ) {u v : D → Row} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {q | retained n τ M b l r (u q) (v q)} := by
  have hm : MeasurableSet {q | withinCell (n+1) l r (u q)} := by
    simp only [withinCell,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i).comp hu) measurableSet_Ioo
  exact hm.inter (measurableSet_strictAt n τ M b (innerGap_meas.comp hu) hv)

def innerHeat (n : ℕ) (u : Row) (w : ℕ → Plane) :=
  traceRow heat (fun _ => 1) n (u 0,w 0) (rest u) (rest w)

@[fun_prop] theorem innerHeat_meas {D : Type} [MeasurableSpace D] (n : ℕ)
    {u : D → Row} {w : D → ℕ → Plane} (hu : Measurable u) (hw : Measurable w) :
    Measurable fun q => innerHeat n (u q) (w q) :=
  measurable_traceRow measurable_heat measurable_const _ (by fun_prop) (by fun_prop) (by fun_prop)

/-- The product of all the band weights and the internal heat factors. -/
def innerProduct (β L : ℝ) (n : ℕ) (p : Ordered.Path Plane) :=
  visitWeight β 0 L (n+1) p * innerHeat n (clockRow p) (placeRow p)

@[fun_prop] theorem innerProduct_meas (β L : ℝ) (n : ℕ) :
    Measurable (innerProduct β L n) := by unfold innerProduct; fun_prop

def strictKernel (τ β L b l r : ℝ) (B : ℝ × Plane → ℝ) (n : ℕ) : Ordered.Path Plane → ℝ :=
  {p | retained n τ (β*L) b l r (clockRow p) (sizeRow β p)}.indicator
    fun p => B ((p 0).1,(p 0).2.1) * (innerProduct β L n p).toReal

theorem strictKernel_meas (τ β L b l r : ℝ) (hB : Measurable B) (n : ℕ) :
    Measurable (strictKernel τ β L b l r B n) :=
  (Measurable.mul (by fun_prop) (innerProduct_meas _ _ _).ennreal_toReal).indicator
    (measurableSet_retained _ _ _ _ _ _ measurable_clockRow (by fun_prop))

theorem strictKernel_eq (h : retained n τ (β*L) b l r (clockRow p) (sizeRow β p))
    (B : ℝ × Plane → ℝ) :
    strictKernel τ β L b l r B n p = B ((p 0).1,(p 0).2.1) * (innerProduct β L n p).toReal :=
  indicator_of_mem h _

theorem strictKernel_zero (h : ¬retained n τ (β*L) b l r (clockRow p) (sizeRow β p))
    (B : ℝ × Plane → ℝ) : strictKernel τ β L b l r B n p = 0 :=
  indicator_of_notMem h _

end NonlinearEW.Positive
