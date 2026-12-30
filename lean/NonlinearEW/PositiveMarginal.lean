import NonlinearEW.PositiveRows
import NonlinearEW.OrderedLaw

/-!
# Squared kernel marginals at fixed visits

A fixed coordinate is evaluated at the supplied atom. A free coordinate
is integrated against the intensity. The same bound on all nonempty
marginals survives both operations at the first coordinate.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive

section Law
variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure X}

def hold (μ : Measure X) (b : Bool) (z : X) := if b then Measure.dirac z else μ

omit [Zero X] in
instance [SFinite μ] (b : Bool) (z : X) : SFinite (hold μ b z) := by
  cases b <;> simp only [hold, Bool.false_eq_true,↓reduceIte] <;> infer_instance

def partialLaw (μ : Measure X) : ℕ → Bits → (ℕ → X) → Measure (ℕ → X)
  | 0, _, _ => Measure.dirac 0
  | k+1, s, p =>
    ((hold μ (s 0) (p 0)).prod (partialLaw μ k (rest s) (rest p))).map (fun v => push v.1 v.2)

instance [SFinite μ] (k : ℕ) (s : Bits) (p : ℕ → X) : SFinite (partialLaw μ k s p) := by
  induction k generalizing s p with
  | zero => rw [partialLaw]; infer_instance
  | succ k ih => rw [partialLaw]; infer_instance

theorem partialLaw_step [SFinite μ] (k : ℕ) (s : Bits) (p : ℕ → X)
    {H : (ℕ → X) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q, H q ∂partialLaw μ (k+1) s p) =
      ∫⁻ z, ∫⁻ q, H (push z q) ∂partialLaw μ k (rest s) (rest p) ∂hold μ (s 0) (p 0) := by
  have hm := measurable_row_push (A := X × (ℕ → X)) measurable_fst measurable_snd
  rw [partialLaw, lintegral_map hH hm]
  exact lintegral_prod _ (hH.comp hm).aemeasurable

theorem partialLaw_fixed [SFinite μ] (k : ℕ) (s : Bits) (p : ℕ → X) (z : X)
    {H : (ℕ → X) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q, H q ∂partialLaw μ (k+1) (push true s) (push z p)) =
      ∫⁻ q, H (push z q) ∂partialLaw μ k s p := by
  rw [partialLaw_step _ _ _ hH]
  exact lintegral_dirac' _ (hH.comp
    (measurable_row_push (A := X × (ℕ → X)) measurable_fst measurable_snd)).lintegral_prod_right'

theorem partialLaw_free [SFinite μ] (k : ℕ) (s : Bits) (p : ℕ → X) (z : X)
    {H : (ℕ → X) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q, H q ∂partialLaw μ (k+1) (push false s) (push z p)) =
      ∫⁻ q, ∫⁻ x, H (push x q) ∂μ ∂partialLaw μ k s p := by
  rw [partialLaw_step _ _ _ hH]
  exact lintegral_lintegral_swap (hH.comp
    (measurable_row_push (A := X × (ℕ → X)) measurable_fst measurable_snd)).aemeasurable

theorem partialLaw_empty (μ : Measure X) (k : ℕ) (p : ℕ → X) :
    partialLaw μ k nonePicked p = rowLaw μ k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [partialLaw, rowLaw, show rest nonePicked = nonePicked from rfl, ih]
    rfl

/-- Uniform bound on all nonempty marginals of a nonnegative density. -/
def Marginals (μ : Measure X) (k : ℕ) (H : (ℕ → X) → ℝ≥0∞) (R : ℝ≥0∞) : Prop :=
  ∀ s p, picked k s → (∫⁻ q, H q ∂partialLaw μ k s p) ≤ R

variable [SFinite μ] {H : (ℕ → X) → ℝ≥0∞} {k : ℕ} {R : ℝ≥0∞}

theorem Marginals.fixed (h : Marginals μ (k+1) H R) (hH : Measurable H) (z : X) :
    Marginals μ k (fun q => H (push z q)) R := by
  intro s p _
  rw [← partialLaw_fixed k s p z hH]
  exact h _ _ (by simp [picked])

theorem Marginals.free (h : Marginals μ (k+1) H R) (hH : Measurable H) :
    Marginals μ k (fun q => ∫⁻ z, H (push z q) ∂μ) R := by
  intro s p hs
  rw [← partialLaw_free k s p 0 hH]
  exact h _ _ (by simp [picked,hs])

theorem Marginals.total (h : Marginals μ (k+1) H R) (hH : Measurable H) (z : X) :
    (∫⁻ q, H (push z q) ∂rowLaw μ k) ≤ R := by
  rw [← partialLaw_empty μ k 0, ← partialLaw_fixed k nonePicked 0 z hH]
  exact h _ _ (by simp [picked])

omit [SFinite μ] in
theorem Marginals.mono {G : (ℕ → X) → ℝ≥0∞} (h : Marginals μ k H R)
    (hg : ∀ p, G p ≤ H p) : Marginals μ k G R := by
  intro s p hs
  exact (lintegral_mono hg).trans (h s p hs)

end Law

theorem rowLaw_eq_raw {X : Type} [MeasurableSpace X] [Zero X] (μ : Measure (Atom X)) (n : ℕ) :
    rowLaw μ n = Ordered.raw μ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowLaw, Ordered.raw, ih]

end NonlinearEW.Positive
