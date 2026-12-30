import NonlinearEW.OrderedBlock

/-!
# Physical form of the strict block

Within its support the restricted kernel is the flat heat chain with the
global cap. The normalized cap is smaller, so every retained normalized
mark lies in the physical band. Only the times and sizes determine
whether a given spatial chain is included.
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

def globalCap (β M t : ℝ) := t*M / β

theorem globalCap_scale (hβ : 0 < β) (M t : ℝ) : β * globalCap β M t = t*M :=
  mul_div_cancel₀ _ hβ.ne'

theorem zoom_size (hα : 0 < α) (ha : 0 < a) (β t : ℝ) (hi : i < n) (p : Path Plane) :
    sizeRow (localCoupling α β a) ((zoom hα ha t).row n p) i = β * (p i).2.2 / a := by
  rw [sizeRow,ClockMap.row_at _ _ _ hi,zoom_atom]
  exact localCoupling_mul α β ha _

theorem zoom_gap (hα : 0 < α) (ha : 0 < a) (t : ℝ) (hi : i < n) (p : Path Plane) :
    innerGap (clockRow ((zoom hα ha t).row (n+1) p)) i =
      ((p i).1 - (p (i+1)).1) / a := by
  rw [innerGap,clockRow,clockRow,ClockMap.row_time _ _ _ (Nat.lt_succ_of_lt hi),
    ClockMap.row_time _ _ _ (Nat.succ_lt_succ hi),zoom_clock,zoom_clock,← sub_div,
    sub_sub_sub_cancel_right]

theorem descending_of_gaps (h : ∀ i < n, 0 < u i) (h₀ : u 0 < t)
    (hg : ∀ i, i+1 < n → u (i+1) < u i) : descending n t u := by
  induction n generalizing u t with
  | zero => trivial
  | succ n ih =>
    refine ⟨⟨h 0 (Nat.succ_pos _),h₀⟩,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      exact ih (u:=rest u) (fun i hi => h _ (Nat.succ_lt_succ hi))
        (hg 0 (by omega)) (fun i hi => hg (i+1) (Nat.succ_lt_succ hi))

theorem block_descending (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β) (hat : a ≤ t)
    (h : blockTerm hα ha β M b K t x n p ≠ 0) : descending (n+1) t (clockRow p) := by
  apply descending_of_gaps
  · exact fun i hi => (sub_nonneg.mpr hat).trans_lt (block_clock hα ha hβ h hi).1
  · exact (block_clock hα ha hβ h (Nat.succ_pos _)).2.trans
      (sub_lt_self _ (mul_pos ha (Real.exp_pos _)))
  · intro i hi
    have he := ((normalized_retained (localCoupling_pos α hβ ha) h).2.gaps i
      (Nat.lt_of_succ_lt_succ hi)).1
    rw [zoom_gap _ _ _ (Nat.lt_of_succ_lt_succ hi)] at he
    exact sub_pos.mp ((div_pos_iff_of_pos_right ha).mp he)

theorem zoom_trace (hα : 0 < α) (ha : 0 < a) (t r : ℝ) (x : Plane) (n : ℕ) (p : Path Plane) :
    traceRow heat (fun _ => 1) n ((zoom hα ha t).clock r,spaceScale a • x)
      (clockRow ((zoom hα ha t).row n p)) (placeRow ((zoom hα ha t).row n p)) =
    traceRow heat (fun _ => 1) n (r,x) (clockRow p) (placeRow p) * ENNReal.ofReal a ^ n := by
  induction n generalizing p x r with
  | zero => simp [traceRow]
  | succ n ih =>
    let A := zoom hα ha t
    have hz : A.atom (p 0) = (A.clock (p 0).1,spaceScale a • (p 0).2.1,jumpScale α a * (p 0).2.2) :=
      zoom_atom hα ha t _
    have ht : A.clock r - A.clock (p 0).1 = (r - (p 0).1)/a := by
      rw [show A = _ from rfl,zoom_clock,zoom_clock,← sub_div,sub_sub_sub_cancel_right]
    rw [traceRow,traceRow]
    change traceRow heat _ n ((A.atom (p 0)).1,(A.atom (p 0)).2.1)
        (clockRow (A.row n (rest p))) (placeRow (A.row n (rest p))) *
        heat (A.clock r - (A.atom (p 0)).1) (spaceScale a • x) (A.atom (p 0)).2.1 = _
    rw [hz]
    simp only [ht,zoom_heat ha]
    simp only [show A = zoom hα ha t from rfl,ih,pow_succ,
      show rest (clockRow p) = clockRow (rest p) from rfl,
      show rest (placeRow p) = placeRow (rest p) from rfl,clockRow,placeRow]
    ring

theorem active_mark (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hat : a ≤ t)
    (h : blockTerm hα ha β M b K t x n p ≠ 0) (hi : i < n+1) :
    (p i).2.2 ∈ Ioc 0 (globalCap β M t) := by
  have hp := normalized_active h i hi
  rw [ClockMap.row_at _ _ _ hi,zoom_atom] at hp
  have hz := (mul_pos_iff_of_pos_left (jumpScale_pos α ha)).mp hp.1
  have hs := (le_div_iff₀ (localCoupling_pos α hβ ha)).mp hp.2
  rw [mul_comm,localCoupling_mul α β ha] at hs
  refine ⟨hz,(le_div_iff₀ hβ).mpr ?_⟩
  rw [mul_comm]
  exact ((div_le_iff₀ ha).mp hs).trans (by nlinarith)

theorem zoom_weight (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hat : a ≤ t)
    (h : blockTerm hα ha β M b K t x n p ≠ 0) (hq : SameData (n+1) p q) :
    visitWeight (localCoupling α β a) 0 (M / localCoupling α β a) (n+1)
        ((zoom hα ha t).row (n+1) q) * ENNReal.ofReal a ^ (n+1) =
      visitWeight β 0 (globalCap β M t) (n+1) q := by
  unfold visitWeight
  have he : ENNReal.ofReal a ^ (n+1) =
      ∏ _i ∈ Finset.range (n+1), ENNReal.ofReal a := by simp
  rw [he,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hl := normalized_active h i hi'
  rw [ClockMap.row_at _ _ _ hi',zoom_atom] at hl ⊢
  simp only [← (hq i hi').2]
  rw [weight,indicator_of_mem hl,weight,indicator_of_mem (active_mark hα ha hβ hM hat h hi'),
    localCoupling_mul _ _ ha,← ENNReal.ofReal_mul
      (div_nonneg (mul_nonneg hβ.le (active_mark hα ha hβ hM hat h hi').1.le) ha.le),
    div_mul_cancel₀ _ ha.ne']

theorem physical_block (hα : 0 < α) (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hat : a ≤ t)
    (h : blockTerm hα ha β M b K t x n p ≠ 0) (hq : SameData (n+1) p q) :
    ENNReal.ofReal (blockTerm hα ha β M b K t x n q) =
      visitWeight β 0 (globalCap β M t) (n+1) q *
        traceRow heat (fun _ => 1) (n+1) (t,x) (clockRow q) (placeRow q) := by
  have he := normalized_retained (localCoupling_pos α hβ ha) h
  rw [hq.clock_zoom,hq.size_zoom] at he
  have hh := zoom_trace hα ha t t x (n+1) q
  rw [zoom_end] at hh
  rw [blockTerm,comp_apply,normalized_explicit (localCoupling_pos α hβ ha) he,hh]
  rw [← zoom_weight hα ha hβ hM hat h hq]
  ring

end NonlinearEW.Ordered
