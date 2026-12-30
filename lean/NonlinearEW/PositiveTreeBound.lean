import NonlinearEW.PositiveTreeCost

/-!
# Pointwise chain estimate

A vertex and an edge each carry two bounds. One pays for a fixed
vertex or a cut edge. The other retains an integrable weight and
contributes exactly the tilt in the full-set cost.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Chain
variable {X : Type} {A W : X → ℝ≥0∞} {E H : X → X → ℝ≥0∞}
    {x : X → X → ℝ} {y : X → ℝ} {τ : ℝ} {M : ℝ≥0∞}
    {n : ℕ} {s : Bits} {z : X} {p : ℕ → X}

def layout (x : X → X → ℝ) (y : X → ℝ) (z : X) (p : ℕ → X) : Path :=
  fun i => (x (push z p i) (p i), y (p i))

@[simp] theorem layout_zero (x : X → X → ℝ) (y : X → ℝ) (z : X) (p : ℕ → X) :
    layout x y z p 0 = (x z (p 0),y (p 0)) := rfl

@[simp] theorem layout_rest (x : X → X → ℝ) (y : X → ℝ) (z : X) (p : ℕ → X) :
    rest (layout x y z p) = layout x y (p 0) (rest p) := by
  funext i
  cases i <;> rfl

def weightProduct (W : X → ℝ≥0∞) (H : X → X → ℝ≥0∞) : ℕ → (ℕ → X) → ℝ≥0∞
  | 0, _ => 1
  | n+1, p => W (p 0) * (entry H n (p 0) (rest p) * weightProduct W H n (rest p))

def Vertex (τ : ℝ) (M : ℝ≥0∞) (y : X → ℝ) (W A : X → ℝ≥0∞) (z : X) :=
  W z ≤ M * ee (-2 * y z / τ) ∧ W z ≤ M * ee (-y z / 2) * A z

def Link (τ : ℝ) (x : X → X → ℝ) (H E : X → X → ℝ≥0∞) (z q : X) :=
  H z q ≤ ee (2 * x z q / τ) ∧ H z q ≤ ee (x z q / 2) * E z q

def Good (τ : ℝ) (M : ℝ≥0∞) (x : X → X → ℝ) (y : X → ℝ)
    (W A : X → ℝ≥0∞) (H E : X → X → ℝ≥0∞) : ℕ → (ℕ → X) → Prop
  | 0, _ => True
  | n+1, p => Vertex τ M y W A (p 0) ∧ (n ≠ 0 → Link τ x H E (p 0) (rest p 0)) ∧
      Good τ M x y W A H E n (rest p)

theorem entry_bound (h : n ≠ 0 → Link τ x H E z (p 0)) (y : X → ℝ) :
    entry H n z p ≤ ee (incoming n (layout x y z p) full / 2) * entry E n z p := by
  cases n with
  | zero => simp [entry,incoming]
  | succ n => simpa [entry,incoming,full] using (h (Nat.succ_ne_zero _)).2

def LooseBound (τ : ℝ) (M : ℝ≥0∞) (x : X → X → ℝ) (y : X → ℝ)
    (W A : X → ℝ≥0∞) (H E : X → X → ℝ≥0∞) (n : ℕ) (s : Bits) (z : X) (p : ℕ → X) :=
  weightProduct W H n p ≤ M^n * openPrice τ n (layout x y z p) s * loose A E n s p

def TiedBound (τ : ℝ) (M : ℝ≥0∞) (x : X → X → ℝ) (y : X → ℝ)
    (W A : X → ℝ≥0∞) (H E : X → X → ℝ≥0∞) (n : ℕ) (s : Bits) (z : X) (p : ℕ → X) :=
  entry H n z p * weightProduct W H n p ≤
    M^n * tiedPrice τ n (layout x y z p) s * tied A E n s z p

theorem loose_step (h : Good τ M x y W A H E (n+1) p)
    (hf : LooseBound τ M x y W A H E n (rest s) (p 0) (rest p))
    (ht : TiedBound τ M x y W A H E n (rest s) (p 0) (rest p)) (z : X) :
    LooseBound τ M x y W A H E (n+1) s z p := by
  unfold LooseBound
  rw [weightProduct,loose,pow_succ]
  cases hs : s 0
  · rw [ite_eq_right Bool.false_ne_true,openPrice_free _ _ _ hs,layout_rest,layout_zero]
    refine (mul_le_mul' h.1.2 (mul_le_mul' (entry_bound h.2.1 y) hf)).trans_eq ?_
    ring
  · rw [ite_eq_left rfl,openPrice_fixed _ _ _ hs,layout_rest,layout_zero]
    refine (mul_le_mul' h.1.1 ht).trans_eq ?_
    ring

theorem tied_cut (hf : LooseBound τ M x y W A H E (n+1) s z p)
    (h : Link τ x H E z (p 0))
    (hs : incoming (n+1) (layout x y z p) s = x z (p 0))
    (hp : loose A E (n+1) s p ≤ tied A E (n+1) s z p) :
    TiedBound τ M x y W A H E (n+1) s z p := by
  unfold TiedBound
  rw [entry,ite_eq_right (Nat.succ_ne_zero _),tiedPrice_cut τ _ _ hs,layout_zero]
  refine (mul_le_mul' h.1 hf).trans (le_trans ?_ (mul_le_mul_right hp _))
  exact le_of_eq (by ring)

theorem tied_step (h : Good τ M x y W A H E (n+1) p)
    (hf : LooseBound τ M x y W A H E (n+1) s z p)
    (ht : TiedBound τ M x y W A H E n (rest s) (p 0) (rest p))
    (he : Link τ x H E z (p 0)) : TiedBound τ M x y W A H E (n+1) s z p := by
  cases hs : s 0
  · rcases incoming_options n (layout x y z p) hs with ⟨hp,hi⟩|hi
    · apply tied_cut hf he hi
      simp [tied,loose,hs,hp]
    unfold TiedBound
    rw [entry,ite_eq_right (Nat.succ_ne_zero _),weightProduct,pow_succ,
      tiedPrice_keep τ _ _ hs hi,layout_rest,layout_zero,tied,ite_eq_right (by simp [hs])]
    refine (mul_le_mul' he.2 (mul_le_mul' h.1.2 ht)).trans
      (le_trans ?_ (mul_le_mul_right le_self_add _))
    exact le_of_eq (by ring)
  · apply tied_cut hf he (by simp [incoming,hs])
    simp [loose,tied,hs]

theorem weightProduct_bound (h : Good τ M x y W A H E n p) (s : Bits) (z : X) :
    LooseBound τ M x y W A H E n s z p ∧
      ((n ≠ 0 → Link τ x H E z (p 0)) → TiedBound τ M x y W A H E n s z p) := by
  induction n generalizing p s z with
  | zero =>
    simp [LooseBound,TiedBound,openPrice,tiedPrice,price,pinned,cost,incoming,
      entry,weightProduct,tied,loose]
  | succ n ih =>
    obtain ⟨hf,ht⟩ := ih h.2.2 (rest s) (p 0)
    have ht' := ht h.2.1
    have hl := loose_step h hf ht' z
    exact ⟨hl,fun he => tied_step h hl ht' (he (Nat.succ_ne_zero _))⟩

/-- Uniform squared marginals from the two costs and the edge integrals. -/
theorem marginal_bound [MeasurableSpace X] [Zero X] {μ : Measure X} [SFinite μ]
    {B C : ℝ≥0∞} {b : ℝ} {f : (ℕ → X) → ℝ≥0∞}
    (hτ : 0 < τ) (ht : τ ≤ 2) (hb : 0 ≤ b) (hedge : EdgeBound μ A E C)
    (hg : ∀ p, f p ≠ 0 → Good τ M x y W A H E n p)
    (hc : ∀ p, f p ≠ 0 → ∀ s, picked n s → b ≤ cost n (layout x y 0 p) s)
    (hu : ∀ p, f p ≠ 0 → 0 ≤ cost n (layout x y 0 p) full)
    (hf : ∀ p, f p ≤ B * weightProduct W H n p) :
    Marginals μ n f (B * (M * (1+2*C))^n * ee (-(b / τ))) := by
  intro s p hs
  have h (q : ℕ → X) :
      f q ≤ B * (M^n * ee (-(b/τ))) * loose A E n s q := by
    by_cases hq : f q = 0
    · rw [hq]; exact bot_le
    rw [mul_assoc]
    refine (hf q).trans (mul_le_mul_right (le_trans (weightProduct_bound
      (hg q hq) s 0).1 ?_) _)
    exact mul_le_mul_left (mul_le_mul_right
      (openPrice_small hτ ht hb (hc q hq s hs) (hu q hq)) _) _
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul _ (hedge.loose_meas _ _),mul_pow]
  refine (mul_le_mul_right ((hedge.tree_bound n s p).1 hs) _).trans_eq ?_
  ring

end Chain
end NonlinearEW.Positive
