import NonlinearEW.OrderedDilate
import NonlinearEW.PositiveStrictEnergy

/-!
# The strict point block and its support

In normalized variables the block has terminal heat factor at time
one. Its upper clock is bounded away from that observation. Physical
coordinates end at t and the block length is a.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive (Row clockRow placeRow sizeRow traceRow descending visitWeight
  strictKernel strictKernel_meas strictKernel_eq strict_support retained
  innerHeat innerProduct innerProduct_finite measurable_heat_at sliceSquare Strict StrictAt
  innerGap vertical)
variable {u v : Row} {r s H : ℝ}

/-- Two finite paths agree in times and marks, with unconstrained locations. -/
def SameData (n : ℕ) (p q : Path Plane) :=
  ∀ i < n, (p i).1 = (q i).1 ∧ (p i).2.2 = (q i).2.2

lemma SameData.refl (n : ℕ) (p : Path Plane) : SameData n p p :=
  fun _ _ => ⟨rfl,rfl⟩

lemma SameData.tail (h : SameData (n+1) p q) : SameData n (rest p) (rest q) :=
  fun i hi => h (i+1) (Nat.succ_lt_succ hi)

lemma SameData.clock_zoom (h : SameData n p q) (hα : 0 < α) (ha : 0 < a) (t : ℝ) :
    clockRow ((zoom hα ha t).row n p) = clockRow ((zoom hα ha t).row n q) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero =>
      simp only [clockRow,ClockMap.row,Positive.push_zero,zoom_atom,(h 0 (Nat.succ_pos _)).1]
    | succ i => exact congrFun (ih h.tail) i

lemma SameData.size_zoom (h : SameData n p q) (hα : 0 < α) (ha : 0 < a) (t β : ℝ) :
    sizeRow β ((zoom hα ha t).row n p) = sizeRow β ((zoom hα ha t).row n q) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero =>
      simp only [sizeRow,ClockMap.row,Positive.push_zero,zoom_atom,(h 0 (Nat.succ_pos _)).2]
    | succ i => exact congrFun (ih h.tail) i

def endHeat (x : Plane) (q : ℝ × Plane) := (heat (1-q.1) x q.2).toReal

@[fun_prop] theorem measurable_endHeat (x : Plane) : Measurable (endHeat x) :=
  (measurable_heat_at (measurable_const.sub measurable_fst)
    measurable_const measurable_snd).ennreal_toReal

def rim (K : ℝ) := 1 - Real.exp (-K)
def entryTime (t a K : ℝ) := t - a * Real.exp (-(K+1))

def normalizedTerm (α β M b K : ℝ) (x : Plane) (n : ℕ) :=
  strictKernel (2-α) β (M/β) b 0 (rim K) (endHeat x) n

def blockTerm (hα : 0 < α) (ha : 0 < a) (β M b K t : ℝ) (x : Plane) (n : ℕ) :=
  normalizedTerm α (localCoupling α β a) M b K (spaceScale a • x) n ∘
    (zoom hα ha t).row (n+1)

@[fun_prop] theorem measurable_normalizedTerm (α β M b K : ℝ) (x : Plane) (n : ℕ) :
    Measurable (normalizedTerm α β M b K x n) :=
  strictKernel_meas _ _ _ _ _ _ (measurable_endHeat _) _

@[fun_prop] theorem measurable_blockTerm (hα : 0 < α) (ha : 0 < a)
    (β M b K t : ℝ) (x : Plane) (n : ℕ) :
    Measurable (blockTerm hα ha β M b K t x n) :=
  (measurable_normalizedTerm ..).comp ((zoom hα ha t).measurable_row _)

theorem normalized_nonneg (α β M b K : ℝ) (x : Plane) (n : ℕ) (p : Path Plane) :
    0 ≤ normalizedTerm α β M b K x n p := by
  unfold normalizedTerm strictKernel
  exact indicator_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _

theorem block_nonneg (hα : 0 < α) (ha : 0 < a)
    (β M b K t : ℝ) (x : Plane) (n : ℕ) (p : Path Plane) :
    0 ≤ blockTerm hα ha β M b K t x n p := normalized_nonneg ..

lemma normalized_retained (hβ : 0 < β) (h : normalizedTerm α β M b K x n p ≠ 0) :
    retained n (2-α) M b 0 (rim K) (clockRow p) (sizeRow β p) := by
  simpa only [mul_div_cancel₀ M hβ.ne'] using strict_support h

lemma normalized_active (h : normalizedTerm α β M b K x n p ≠ 0) :
    ∀ i < n+1, (p i).2.2 ∈ Ioc 0 (M/β) := by
  intro i hi
  by_contra hz
  have he : visitWeight β 0 (M/β) (n+1) p = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [weight,hz])
  apply h
  rw [normalizedTerm,strictKernel_eq (strict_support h),innerProduct,he,zero_mul,
    ENNReal.toReal_zero,mul_zero]

lemma normalized_explicit (hβ : 0 < β)
    (h : retained n (2-α) M b 0 (rim K) (clockRow p) (sizeRow β p)) :
    ENNReal.ofReal (normalizedTerm α β M b K x n p) =
      visitWeight β 0 (M/β) (n+1) p *
        traceRow heat (fun _ => 1) (n+1) (1,x) (clockRow p) (placeRow p) := by
  have he : β * (M/β) = M := mul_div_cancel₀ M hβ.ne'
  rw [normalizedTerm,strictKernel_eq (by rw [he]; exact h),endHeat,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (heat_ne_top _ _ _),
    ENNReal.ofReal_toReal (innerProduct_finite _ _ _ _),innerProduct,innerHeat,traceRow]
  simp only [clockRow,placeRow]
  ring

theorem block_clock (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β)
    (h : blockTerm hα ha β M b K t x n p ≠ 0) (hi : i < n+1) :
    (p i).1 ∈ Ioo (t-a) (t-a*Real.exp (-K)) := by
  have hh := normalized_retained (localCoupling_pos α hβ ha) h
  have hp := hh.1 i hi
  simp only [clockRow,ClockMap.row_time _ _ _ hi,zoom_clock,rim,mem_Ioo] at hp
  exact ⟨sub_pos.mp ((lt_div_iff₀ ha).mp hp.1 |>.trans_eq' (zero_mul _)),
    by linarith [(div_lt_iff₀ ha).mp hp.2]⟩

theorem block_interval (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β) :
    Inside (n+1) (Prod.fst ⁻¹' Ioo (t-a) (entryTime t a K))
      (blockTerm hα ha β M b K t x n) := by
  intro p hp i hi
  have h := block_clock hα ha hβ hp hi
  exact ⟨h.1,h.2.trans (sub_lt_sub_left (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (by linarith : -(K+1) < -K)) ha) _)⟩

end NonlinearEW.Ordered
