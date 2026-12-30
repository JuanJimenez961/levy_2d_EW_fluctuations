import NonlinearEW.PositiveStrictMask
import NonlinearEW.PositiveFourthLimit

/-!
# Applying the chain estimate to the restricted kernel
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

namespace Chain

def vertexWeight (β L : ℝ) (z : Atom Plane) := weight β 0 L z.2.2 ^ 2
def edgeWeight (z q : Atom Plane) := heat (z.1-q.1) z.2.1 q.2.1 ^ 2
def edgeHeight (τ : ℝ) (z q : Atom Plane) := vertical τ 1 (z.1-q.1)
def sizeHeight (τ β L : ℝ) (z : Atom Plane) := vertical τ (β*L) (β*z.2.2)

theorem visitWeight_succ (β L : ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    visitWeight β 0 L (n+1) p =
      visitWeight β 0 L n (rest p) * weight β 0 L (p 0).2.2 := by
  rw [visitWeight,prod_range_succ']
  rfl

theorem innerHeat_succ (n : ℕ) (p : Ordered.Path Plane) :
    innerHeat (n+1) (clockRow p) (placeRow p) =
      innerHeat n (clockRow (rest p)) (placeRow (rest p)) *
        heat ((p 0).1-(rest p 0).1) (p 0).2.1 (rest p 0).2.1 := rfl

theorem innerProduct_sq (β L : ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    innerProduct β L n p ^ 2 =
      weightProduct (vertexWeight β L) edgeWeight (n+1) p := by
  induction n generalizing p with
  | zero => simp [innerProduct,innerHeat,traceRow,weightProduct,vertexWeight,entry,visitWeight]
  | succ n ih =>
    rw [weightProduct,← ih,entry,ite_eq_right (Nat.succ_ne_zero _),edgeWeight,vertexWeight,
      innerProduct,innerProduct,innerHeat_succ,visitWeight_succ]
    ring

theorem vertex_valid (hτ : 0 < τ) (hβ : 0 < β) (hM : 1 ≤ β*L) (z : Atom Plane) :
    Vertex τ (ENNReal.ofReal (β*L)^2) (sizeHeight τ β L)
      (vertexWeight β L) (tiltedVertex τ β L) z := by
  have hp := zero_lt_one.trans_le hM
  let v := β*z.2.2
  let y := vertical τ (β*L) v
  have hm : 1 ≤ ENNReal.ofReal (β*L)^2 :=
    one_le_pow₀ (ENNReal.one_le_ofReal.mpr hM)
  constructor
  · by_cases hz : z.2.2 ∈ Set.Ioc 0 L
    · have hv : 0 < v := mul_pos hβ hz.1
      have h : ENNReal.ofReal v = ENNReal.ofReal (β*L) * ee (-(y/τ)) := by
        rw [ee,← ENNReal.ofReal_mul hp.le]
        exact congrArg ENNReal.ofReal (fromLog_vertical hτ hp hv).symm
      rw [vertexWeight,weight,indicator_of_mem hz]
      change ENNReal.ofReal v ^ 2 ≤ _ * ee (-2*y/τ)
      rw [h,mul_pow,sq (ee _),← ee_add,show -(y/τ) + -(y/τ) = -2*y/τ by ring]
    · simp [vertexWeight,weight,hz]
  · refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hm _) _)
    change vertexWeight β L z ≤ 1 * ee (-y/2) * (vertexWeight β L z * ee (y/2))
    rw [one_mul,← mul_assoc,mul_comm _ (vertexWeight _ _ _),mul_assoc,← ee_add,
      show -y/2+y/2 = 0 by ring,ee_zero,mul_one]

theorem link_valid (hτ : 0 < τ) {z q : Atom Plane} (hd : z.1-q.1 ∈ Set.Ioc 0 1) :
    Link τ (edgeHeight τ) edgeWeight (tiltedEdge τ) z q := by
  let d := z.1-q.1
  let x := vertical τ 1 d
  constructor
  · have he : ee (x/τ) = ENNReal.ofReal d⁻¹ := by
      unfold x vertical
      rw [ee,mul_div_cancel_left₀ _ hτ.ne',one_div,exp_log (inv_pos.mpr hd.1)]
    refine (pow_le_pow_left' (planar_heat_le hd.1 _ _) 2).trans_eq ?_
    change ENNReal.ofReal d⁻¹ ^ 2 = ee (2*x/τ)
    rw [← he,sq,← ee_add,show x/τ+x/τ = 2*x/τ by ring]
  · rw [tiltedEdge,tiltedHeat,indicator_of_mem hd]
    change edgeWeight z q ≤ ee (x/2) * (edgeWeight z q * ee (-x/2))
    rw [← mul_assoc,mul_comm _ (edgeWeight _ _),mul_assoc,← ee_add,
      show x/2 + -x/2 = 0 by ring,ee_zero,mul_one]

theorem heat_good (hτ : 0 < τ) (hβ : 0 < β) (hM : 1 ≤ β*L)
    (hd : ∀ i < n, innerGap (clockRow p) i ∈ Set.Ioc 0 1) :
    Good τ (ENNReal.ofReal (β*L)^2) (edgeHeight τ) (sizeHeight τ β L)
      (vertexWeight β L) (tiltedVertex τ β L) edgeWeight (tiltedEdge τ) (n+1) p := by
  induction n generalizing p with
  | zero => exact ⟨vertex_valid hτ hβ hM _,fun h => False.elim (h rfl),trivial⟩
  | succ n ih =>
    exact ⟨vertex_valid hτ hβ hM _,fun _ => link_valid hτ (hd 0 (Nat.succ_pos _)),
      ih (p := rest p) (fun i hi => hd _ (Nat.succ_lt_succ hi))⟩

end Chain


def fixedBound (κ M τ b : ℝ) (H : ℝ≥0∞) (n : ℕ) :=
  H^2 * (ENNReal.ofReal M ^ 2 * (1 + 2 * (4 * ENNReal.ofReal (zParam κ M τ))))^(n+1) *
    Chain.ee (-(b/τ))

theorem strict_support (hp : strictKernel τ β L b l r B n p ≠ 0) :
    retained n τ (β*L) b l r (clockRow p) (sizeRow β p) := by
  by_contra h
  exact hp (strictKernel_zero h _)

theorem strict_le {H : ℝ≥0∞} (hB : ∀ q : ℝ × Plane, q.1 ∈ Set.Ioo l r → ‖B q‖ₑ ≤ H)
    (τ β L b : ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    ‖strictKernel τ β L b l r B n p‖ₑ ≤ H * innerProduct β L n p := by
  by_cases h : retained n τ (β*L) b l r (clockRow p) (sizeRow β p)
  · rw [strictKernel_eq h,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact mul_le_mul' (hB _ (h.1 0 (Nat.succ_pos _))) ENNReal.ofReal_toReal_le
  · rw [strictKernel_zero h,eNorm_zero]; exact bot_le

theorem strict_fixed (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hk : 0 ≤ κ)
    (he : α * β ^ α = κ * (2-α)^2) (hM : 1 ≤ β*L) (hb : 0 ≤ b)
    {H : ℝ≥0∞} (hB : ∀ q : ℝ × Plane, q.1 ∈ Set.Ioo l r → ‖B q‖ₑ ≤ H) (n : ℕ) :
    Marginals (intensity 2 α) (n+1)
      (fun p => ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2)
      (fixedBound κ (β*L) (2-α) b H n) := by
  have hτ := sub_pos.mpr ha'
  have h (p : Ordered.Path Plane) (hp : ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2 ≠ 0) :
      Strict n (2-α) (β*L) b (clockRow p) (sizeRow β p) :=
    (strict_support (l := l) (r := r) (B := B) (fun h => hp (by simp [h]))).2
  have hc (p : Ordered.Path Plane) (hp : ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2 ≠ 0)
      (s : Bits) (hs : picked (n+1) s) :
      b ≤ cost (n+1) (Chain.layout (Chain.edgeHeight (2-α))
        (Chain.sizeHeight (2-α) β L) 0 p) s := by
    refine le_trans ?_ ((h p hp).cost_le (fun i hi => le_rfl) (fun i hi => le_rfl) hs)
    exact le_mul_of_one_le_left hb (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine Chain.marginal_bound (W := Chain.vertexWeight β L) (H := Chain.edgeWeight) hτ (by linarith : 2-α ≤ 2) hb
    (Chain.heat_edges ha ha' hβ hk he (zero_lt_one.trans_le hM)) ?_ hc ?_ ?_
  · intro p hp
    exact Chain.heat_good hτ hβ hM (fun _ hi => (h p hp).upper hτ hb hi)
  · intro p hp
    exact hb.trans (hc p hp _ (by simp [picked,Chain.full]))
  · intro p
    rw [← Chain.innerProduct_sq, ← mul_pow]
    exact pow_le_pow_left' (strict_le hB _ _ _ _ n p) _

theorem strict_ordered_fourth
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hk : 0 ≤ κ)
    (he : α * β ^ α = κ * (2-α)^2) (hM : 1 ≤ β*L) (hb : 0 ≤ b)
    (hm : Measurable B) {H : ℝ≥0∞} (hB : ∀ q : ℝ × Plane, q.1 ∈ Set.Ioo l r → ‖B q‖ₑ ≤ H)
    (hf : MemLp (strictKernel (2-α) β L b l r B n) 2
      (Ordered.simplex (intensity 2 α) (n+1) t)) :
    (∫⁻ ω, ‖Ordered.integralL2 hN (n+1) t (hf.toLp _) ω‖ₑ ^ 4 ∂P) ≤
      Moment.estimate (n+1) (fixedBound κ (β*L) (2-α) b H n)
        (∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
          ∂Ordered.simplex (intensity 2 α) (n+1) t) := by
  refine Moment.orderedL2_fourth hN (strictKernel_meas _ _ _ _ _ _ hm _) hf
    ((strict_fixed ha ha' hβ hk he hM hb hB n).mono ?_)
  intro p
  by_cases hp : Ordered.before (n+1) t p <;> simp [Moment.orderedSquare,indicator,hp]

end NonlinearEW.Positive
