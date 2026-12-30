import NonlinearEW.OrderedPhysical

/-!
# Heat products that restart from the observation point

The Boolean row specifies edges coming directly from the observation
point. At all other positions the ordinary heat chain continues from the
preceding vertex.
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
open NonlinearEW.Positive (Bits picked incoming cost pinned height marginPath coords
  lengths lengths_inner checkPath marks rowLaw row_ae marks_ae atomChi)
variable {E : Row} {S : Bits}
open NonlinearEW.Positive (paste nonePicked row_step heatUnit planar_symm planar_heat
  heat_square halfHeat measurable_traceRow measurable_row_rest)
variable {w : ℕ → Plane} {σ d e : ℝ}

def restart (t : ℝ) (x : Plane) : Bits → ℕ → ℝ × Plane → Row → (ℕ → Plane) → ℝ≥0∞
  | _,0,_,_,_ => 1
  | S,n+1,q,u,w =>
    restart t x (rest S) n (u 0,w 0) (rest u) (rest w) *
      heat ((if S 0 then t else q.1) - u 0) (if S 0 then x else q.2) (w 0)

def fresh : Bits := push true nonePicked

theorem restart_no (t : ℝ) (x : Plane) (n : ℕ) (q : ℝ × Plane) (u : Row) (w : ℕ → Plane) :
    restart t x nonePicked n q u w = traceRow heat (fun _ => 1) n q u w := by
  induction n generalizing q u w with
  | zero => rfl
  | succ n ih =>
    rw [restart,traceRow]
    exact congrArg (· * heat (q.1-u 0) q.2 (w 0)) (ih _ _ _)

theorem restart_fresh (t : ℝ) (x : Plane) (n : ℕ) (q : ℝ × Plane) (u : Row) (w : ℕ → Plane) :
    restart t x fresh n q u w = traceRow heat (fun _ => 1) n (t,x) u w := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg (· * heat (t-u 0) x (w 0)) (restart_no t x n _ _ _)

@[fun_prop] theorem measurable_restart {D : Type} [MeasurableSpace D] (t : ℝ) (x : Plane)
    (S : Bits) (n : ℕ) {q : D → ℝ × Plane} {u : D → Row} {w : D → ℕ → Plane}
    (hq : Measurable q) (hu : Measurable u) (hw : Measurable w) :
    Measurable fun a => restart t x S n (q a) (u a) (w a) := by
  induction n generalizing S q u w with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [restart]
    have h₀ := (measurable_pi_apply 0).comp hu
    have h₁ := (measurable_pi_apply 0).comp hw
    apply Measurable.mul (ih _ (h₀.prodMk h₁) (measurable_row_rest.comp hu)
      (measurable_row_rest.comp hw))
    cases hs : S 0 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem restart_concat (t : ℝ) (x : Plane) (S : Bits) (k l : ℕ) (v : ℝ × Plane)
    (p : Path Plane) :
    restart t x (paste k S fresh) (k+l) v (clockRow p) (placeRow p) =
      restart t x S k v (clockRow (front k p)) (placeRow (front k p)) *
      traceRow heat (fun _ => 1) l (t,x) (clockRow (back k p)) (placeRow (back k p)) := by
  induction k generalizing p S v with
  | zero => simp [paste,restart_fresh,restart]
  | succ k ih =>
    have hp : p = push (p 0) (rest p) := by funext i; cases i <;> rfl
    rw [Nat.succ_add,paste,restart,restart]
    conv_rhs => rw [hp,front_push,back_push]
    change restart t x (paste k (rest S) fresh) (k+l) ((p 0).1,(p 0).2.1)
        (clockRow (rest p)) (placeRow (rest p)) * _ = _
    rw [ih]
    rw [mul_right_comm]
    rfl

theorem visitWeight_concat (β L : ℝ) (k l : ℕ) (p : Path Plane) :
    visitWeight β 0 L (k+l) p =
      visitWeight β 0 L k (front k p) * visitWeight β 0 L l (back k p) := by
  rw [visitWeight,visitWeight,visitWeight,Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [front,ite_eq_left (Finset.mem_range.mp hi)]

theorem SameData.front (h : SameData (k+l) p q) :
    SameData k (Ordered.front k p) (Ordered.front k q) := by
  intro i hi
  simpa only [Ordered.front,ite_eq_left hi] using h i (by omega)

theorem SameData.back (h : SameData (k+l) p q) :
    SameData l (Ordered.back k p) (Ordered.back k q) := by
  intro i hi
  exact h (k+i) (by omega)

/-- For every active set of times and marks the whole spatial fiber is a
restarted heat product, including the band weights. -/
def SpatialForm (t β L : ℝ) (x : Plane) (k : ℕ) (F : Path Plane → ℝ) :=
  ∃ S : Bits, ∀ p, F p ≠ 0 → ∀ q, SameData k p q →
    ENNReal.ofReal (F q) = visitWeight β 0 L k q *
      restart t x S k (t,x) (clockRow q) (placeRow q)

lemma SpatialForm.one (t β L : ℝ) (x : Plane) : SpatialForm t β L x 0 (fun _ => 1) := by
  exact ⟨nonePicked,fun _ _ _ _ => by simp [visitWeight,restart]⟩

theorem SpatialForm.append {F G : Path Plane → ℝ} (hf : SpatialForm t β L x k F)
    (h₀ : ∀ p, 0 ≤ F p)
    (hg : ∀ p, G p ≠ 0 → ∀ q, SameData l p q →
      ENNReal.ofReal (G q) = visitWeight β 0 L l q *
        traceRow heat (fun _ => 1) l (t,x) (clockRow q) (placeRow q)) :
    SpatialForm t β L x (k+l) (concat k F G) := by
  obtain ⟨S,hS⟩ := hf
  refine ⟨paste k S fresh,fun p hp q hq => ?_⟩
  obtain ⟨hp₁,hp₂⟩ := mul_ne_zero_iff.mp hp
  rw [concat,ENNReal.ofReal_mul (h₀ _),hS _ hp₁ _ hq.front,hg _ hp₂ _ hq.back,
    visitWeight_concat,restart_concat]
  ring

end NonlinearEW.Ordered
