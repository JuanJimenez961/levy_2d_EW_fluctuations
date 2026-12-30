import NonlinearEW.OrderedReplacement
import NonlinearEW.PositiveSchedule

/-!
# A vanishing gap between unit logarithmic blocks

In rescaled time the block ends at `1 - exp (-1)`. By deleting a
terminal strip of width τ we provide a buffer without losing a fixed
fraction of the logarithmic variance. All normalized integrals may use
the same time horizon one.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (Plane Row retained Strict StrictAt innerGap strictKernel strictKernel_eq
  strict_support withinCell clockRow sizeRow area area_nn sliceSquare Slab Control Setup
  ell smallScale vertical leftTime rightTime segment)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat
variable {α β κ τ M L a b l r s : ℝ}
    {n k i j m J : ℕ} {p u : Path Plane} {F : Path Plane → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α))

structure Strip (α β κ M b : ℝ) : Prop extends Arrangement α β κ 1 M 0 b where
  short : 2-α ≤ rim 1
  deep : smallScale (2-α) ≤ b/2

lemma Strip.pos (h : Strip α β κ M b) : 0 < 2-α := sub_pos.mpr h.upper

def earlyEnd (τ : ℝ) (q : ℝ × Plane) :=
  if q.1 < rim 1-τ then endHeat 0 q else 0

lemma early_meas (τ : ℝ) : Measurable (earlyEnd τ) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) (measurable_endHeat 0)
    measurable_const

lemma early_slice (hs : s < rim 1-τ) :
    sliceSquare (earlyEnd τ) s = sliceSquare (endHeat 0) s := by
  simp [sliceSquare,earlyEnd,hs]

lemma late_slice (hs : rim 1-τ ≤ s) : sliceSquare (earlyEnd τ) s = 0 := by
  simp [sliceSquare,earlyEnd,not_lt.mpr hs]

theorem early_control (hτ : 0 ≤ τ) :
    Control 1 (earlyEnd τ) (endBound 1) (sliceBound 1) := by
  have h := end_control 1 0
  refine ⟨early_meas τ,h.bound,h.energy,?_,?_⟩
  · intro q hq
    rw [earlyEnd]
    split
    next hs => exact h.size q ⟨hq.1,by linarith⟩
    simp only [abs_zero]
    exact h.bound
  intro s hs
  rcases lt_or_ge s (rim 1-τ) with hh | hh
  · rw [early_slice hh]
    exact h.slice s ⟨hs.1,by linarith⟩
  rw [late_slice hh]
  exact zero_le

theorem early_area (hτ : 0 ≤ τ) (hl : τ ≤ rim 1) :
    |area (earlyEnd τ) 0 1 - 1/(4*π)| ≤ sliceBound 1 * τ := by
  have hh := end_control 1 0
  have hh' := early_control hτ
  have hp : 0 ≤ rim 1-τ := sub_nonneg.mpr hl
  have he : rim 1-τ ≤ rim 1 := sub_le_self _ hτ
  have hs := hh.area_split (rim_slab zero_le_one) hp he
  rw [end_area zero_le_one] at hs
  have hb := hh.area_le (show Slab (rim 1) (rim 1-τ) (rim 1) from ⟨hp,he,le_rfl⟩)
  rw [sub_sub_cancel] at hb
  have hn : area (earlyEnd τ) (rim 1-τ) 1 = 0 := by
    unfold area
    rw [setLIntegral_congr_fun measurableSet_Ioo (g:=fun _ => 0)
      (fun s hs => late_slice hs.1.le)]
    simp
  have ha : area (earlyEnd τ) 0 (rim 1-τ) = area (endHeat 0) 0 (rim 1-τ) := by
    unfold area
    rw [setLIntegral_congr_fun measurableSet_Ioo (g:=sliceSquare (endHeat 0))
      (fun s hs => early_slice hs.2)]
  rw [hh'.area_split (show Slab 1 0 1 from ⟨le_rfl,zero_le_one,le_rfl⟩)
    hp (he.trans (rim_lt _).le),ha,hn,add_zero,hs,sub_add_cancel_left,abs_neg,
    abs_of_nonneg (area_nn ..)]
  exact hb

def rawCell (α β M b l r : ℝ) (n : ℕ) :=
  strictKernel (2-α) β (M/β) b l r (earlyEnd (2-α)) n

theorem raw_early (hp : rawCell α β M b l r n p ≠ 0) :
    (p 0).1 < rim 1-(2-α) := by
  by_contra he
  apply hp
  rw [rawCell,strictKernel_eq (strict_support hp)]
  simp [earlyEnd,he]

theorem raw_trim (hα : α < 2) (hl : 0 ≤ l)
    (hp : rawCell α β M b l r n p ≠ 0)
    (ht : clockRow p = clockRow u) (hv : sizeRow β p = sizeRow β u) :
    rawCell α β M b l r n u = normalizedTerm α β M b 1 0 n u := by
  have hh := strict_support hp
  have hs : (u 0).1 < rim 1-(2-α) := by
    change clockRow u 0 < _
    rw [← ht]
    exact raw_early hp
  rw [ht,hv] at hh
  have he : ∀ i < n+1, clockRow u i < rim 1 := by
    intro i hi
    induction i with
    | zero => change (u 0).1 < _; linarith
    | succ i ih =>
      have hl := (hh.2.gaps i (Nat.lt_of_succ_lt_succ hi)).1
      exact (sub_pos.mp hl).trans (ih (by omega))
  have hf : Positive.retained n (2-α) (β*(M/β)) b 0 (rim 1) (clockRow u) (sizeRow β u) :=
    ⟨fun i hi => ⟨hl.trans_lt (hh.1 i hi).1,he i hi⟩,hh.2⟩
  rw [rawCell,normalizedTerm,strictKernel_eq hh,strictKernel_eq hf]
  simp [earlyEnd,hs]

end Rate
end NonlinearEW.Ordered
