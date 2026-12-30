import NonlinearEW.PositiveHalfHeat
import NonlinearEW.PositiveSigned
import StablePAM.Moments.KernelMoment

/-!
# A heat bridge through selected visits

Conditioning on the first visit and bounding its conditional density
gives a pointwise estimate for the entire bridge. The product of
conditional time factors telescopes.
-/
open MeasureTheory StablePAM Real Finset Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

theorem planar_heat_le {t : ℝ} (ht : 0 < t) (x y : Plane) :
    heat t x y ≤ ENNReal.ofReal t⁻¹ := by
  rw [planar_heat ht]
  apply ENNReal.ofReal_le_ofReal
  have he : exp (-(∑ i, (x i - y i)^2) / (2*t)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  exact inv_anti₀ ht (le_mul_of_one_le_left ht.le (by linarith [Real.two_le_pi]))

theorem conditional_heat {a t : ℝ} (ha : 0 < a) (hat : a < t) (x y w : Plane) :
    ENNReal.ofReal a * (heat (t-a) x w * heat a w y) ≤
      ENNReal.ofReal t * ENNReal.ofReal (t-a)⁻¹ * heat t x y := by
  have ht := ha.trans hat
  have hd := sub_pos.mpr hat
  rw [heat_mul_heat hd ha,sub_add_cancel]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (planar_heat_le (by positivity) _ _))).trans (le_of_eq ?_)
  rw [mul_left_comm,mul_comm _ (heat t x y),← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_mul ht.le]
  congr 2
  field_simp

theorem traceRow_bridge_le (y : Plane) {n : ℕ} {u : Row} {q : ℝ × Plane}
    (ht : 0 < q.1) (hu : descending n q.1 u) (w : ℕ → Plane) :
    traceRow heat (kprof heat 0 y) n q u w ≤
      ENNReal.ofReal q.1 * reciprocal (n+1) (lengths n q.1 u) * heat q.1 q.2 y := by
  induction n generalizing q u w with
  | zero =>
    simp only [traceRow,kprof,sub_zero,reciprocal_succ,reciprocal_zero,lengths,push_zero,one_mul]
    rw [← ENNReal.ofReal_mul ht.le,mul_inv_cancel₀ ht.ne',ENNReal.ofReal_one,one_mul]
  | succ n ih =>
    rw [traceRow,lengths,reciprocal_succ (n+1),rest_push,push_zero]
    refine (mul_le_mul' (ih (q := (u 0,w 0)) hu.1.1 hu.2 _ ) le_rfl).trans ?_
    let R := reciprocal (n+1) (lengths n (u 0) (rest u))
    calc
      _ = R * (ENNReal.ofReal (u 0) * (heat (q.1-u 0) q.2 (w 0) * heat (u 0) (w 0) y)) := by
        unfold R
        ring
      _ ≤ _ := (mul_le_mul' le_rfl (conditional_heat hu.1.1 hu.1.2 _ _ _)).trans
        (le_of_eq (by unfold R; ring))

theorem prod_subrow {X Y : Type} [Zero X] [CommMonoid Y] (f : X → Y)
    (n : ℕ) (p : ℕ → X) (s : Bits) :
    (∏ i ∈ range (selected n s).card, f (subrow n p s i)) =
      ∏ i ∈ selected n s, f (p i) := by
  induction n generalizing p s with
  | zero => simp [selected]
  | succ n ih =>
    rw [card_selected_succ,prod_selected_succ,subrow]
    split
    · rw [prod_range_succ',push_zero]
      refine congrArg (· * f (p 0)) (ih (rest p) (rest s))
    · rw [Nat.add_zero,mul_one]
      exact ih (rest p) (rest s)

theorem visitWeight_selected {β b L : ℝ} {n : ℕ} {p : Ordered.Path Plane}
    (hp : visitWeight β b L n p ≠ 0) {J : Finset ℕ} (hJ : J ⊆ range n) :
    (∀ i ∈ J, 0 < sizeRow β p i) ∧
      visitWeight β b L J.card (subrow n p (bits J)) =
        ENNReal.ofReal (∏ i ∈ J, sizeRow β p i) := by
  have hw (i : ℕ) (hi : i ∈ J) : weight β b L (p i).2.2 ≠ 0 := by
    intro hz
    exact hp (prod_eq_zero (hJ hi) hz)
  have he (i : ℕ) (hi : i ∈ J) :
      weight β b L (p i).2.2 = ENNReal.ofReal (sizeRow β p i) := by
    have h := hw i hi
    unfold weight at h ⊢
    by_cases h' : (p i).2.2 ∈ Set.Ioc b L
    · rw [Set.indicator_of_mem h']
      rfl
    exact (h (Set.indicator_of_notMem h' _)).elim
  have hs (i : ℕ) (hi : i ∈ J) : 0 < sizeRow β p i :=
    ENNReal.ofReal_ne_zero_iff.mp ((he i hi) ▸ hw i hi)
  refine ⟨hs,?_⟩
  have hprod := prod_subrow (fun z : Atom Plane => weight β b L z.2.2) n p (bits J)
  rw [selected_bits hJ] at hprod
  rw [visitWeight,hprod,ENNReal.ofReal_prod_of_nonneg (fun i hi => (hs i hi).le)]
  exact prod_congr rfl he

theorem selected_heat_bound {β b L t : ℝ} (ht : 0 < t) (x y : Plane)
    {n : ℕ} {p : Ordered.Path Plane} (hp : band β b L n t p ≠ 0)
    {J : Finset ℕ} (hJ : J ⊆ range n) {q : ℝ} (hq : 0 ≤ q) :
    (Ordered.heatProduct (weight β b L) 0 (kprof heat 0 y) J.card (t,x)
       (subrow n p (bits J)) / heat t x y) ^ q ≤
      ENNReal.ofReal (ratio .bridge n t J (clockRow p) (sizeRow β p) ^ q) := by
  have hu : descending n t (clockRow p) := by
    by_contra h
    exact hp (Set.indicator_of_notMem h _)
  rw [band,Set.indicator_of_mem hu] at hp
  obtain ⟨hs,hw⟩ := visitWeight_selected hp hJ
  have hu' := descending_selection hu hJ
  have hd := lengths_pos ht hu'
  have hv := prod_pos hs
  have hd' (i : ℕ) (hi : i ∈ range (J.card+1)) := hd i (Nat.le_of_lt_succ (mem_range.mp hi))
  conv_rhs => rw [ratio_bridge _ _ _ _ hJ,div_eq_mul_inv,← prod_inv_distrib]
  have hpos := prod_pos (fun i hi => inv_pos.mpr (hd' i hi))
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
  apply ENNReal.rpow_le_rpow _ hq
  apply ENNReal.div_le_of_le_mul
  have hh : descending J.card t (clockRow (subrow n p (bits J))) := by
    rw [clock_subrow]
    exact hu'
  rw [heatProduct_rows,band,clock_subrow,Set.indicator_of_mem hh,hw,
    ENNReal.ofReal_mul (mul_pos ht hv).le,ENNReal.ofReal_mul ht.le,
    ENNReal.ofReal_prod_of_nonneg (fun i hi => (inv_pos.mpr (hd' i hi)).le)]
  refine (mul_le_mul' le_rfl (traceRow_bridge_le y (q := (t,x)) ht hu' _)).trans
    (le_of_eq ?_)
  unfold reciprocal
  ring

/-- The signed estimate tested against a fractional power of the bridge
through any subset of the added visits. -/
theorem heat_mobius_selected {α β b L t T κ q : ℝ}
    (ha : 1+q < α) (ha' : α < 2) (hq : 0 ≤ q)
    (hβ : 0 < β) (hb : 0 ≤ b) (hM : 1 ≤ β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n)
    (x y : Plane) :
    (∫⁻ p, Ordered.heatProduct (weight β b L) 0 (kprof heat 0 y) n (t,x) p *
        (‖Ordered.mobius (atomChi .bridge (2-α) (β*L) t β) n p‖ₑ *
          (Ordered.heatProduct (weight β b L) 0 (kprof heat 0 y) J.card (t,x)
             (subrow n p (bits J)) / heat t x y) ^ q)
      ∂Ordered.simplex (intensity 2 α) n t) ≤
      heat t x y * (2^n * ENNReal.ofReal (badBound .bridge n α κ (β*L) T q)) := by
  have h := heat_mobius_ratio (isHarmonic_kprof _ isTransitionDensity_heat 0 y)
    ha ha' hq hβ hb hM ht hT hk hn hJ x .bridge
  rw [show kprof heat 0 y (t,x) = heat t x y by rw [kprof,sub_zero]] at h
  refine le_trans (lintegral_mono fun p => ?_) h
  by_cases hp : band β b L n t p = 0
  · rw [heatProduct_rows,hp,zero_mul,zero_mul,zero_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (selected_heat_bound ht x y hp hJ hq))

end NonlinearEW.Positive
