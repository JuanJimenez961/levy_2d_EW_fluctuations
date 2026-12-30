import NonlinearEW.OrderedProduct

/-!
# Ordered integrals under time-preserving changes of variables

The clock may change by any strictly increasing map. The transformation
on atoms preserves intensity. The deterministic paths are padded by
zero after transport, so translations do not move the unused entries.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}
open NonlinearEW.Positive.Moment (spanCut spanCut_domain spanCut_tendsto)
open scoped RealInnerProductSpace

/-- An intensity-preserving atom transformation with increasing clock. -/
structure ClockMap (μ : Measure (Atom X)) where
  atom : Atom X ≃ᵐ Atom X
  clock : ℝ → ℝ
  mono : StrictMono clock
  time : ∀ z, (atom z).1 = clock z.1
  invariant : μ.map atom = μ

namespace ClockMap

variable (a : ClockMap μ)

def row : ℕ → Path X → Path X
  | 0, _ => 0
  | k+1, p => push (a.atom (p 0)) (row k (rest p))

omit [SigmaFinite μ] in
@[simp] theorem row_push (k : ℕ) (z : Atom X) (p : Path X) :
    a.row (k+1) (push z p) = push (a.atom z) (a.row k p) := rfl

omit [SigmaFinite μ] in
lemma row_at (k : ℕ) (p : Path X) {i : ℕ} (hi : i < k) :
    a.row k p i = a.atom (p i) := by
  induction k generalizing p i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (Nat.succ_lt_succ_iff.mp hi)

omit [SigmaFinite μ] in
lemma row_time (k : ℕ) (p : Path X) {i : ℕ} (hi : i < k) :
    (a.row k p i).1 = a.clock (p i).1 := by rw [a.row_at _ _ hi,a.time]

omit [SigmaFinite μ] in
@[fun_prop] theorem measurable_row (k : ℕ) : Measurable (a.row k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_push (a.atom.measurable.comp (measurable_pi_apply 0)) (ih.comp measurable_rest)

omit [SigmaFinite μ] in
theorem before_iff (k : ℕ) (t : ℝ) (p : Path X) :
    before k (a.clock t) (a.row k p) ↔ before k t p := by
  induction k generalizing t p with
  | zero => rfl
  | succ k ih =>
    simp only [before,row,Positive.push_zero,Positive.rest_push,a.time,a.mono.lt_iff_lt,ih]

theorem raw_transport (k : ℕ) {f : Path X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂raw μ k) = ∫⁻ p, f (a.row k p) ∂raw μ k := by
  induction k generalizing f with
  | zero =>
    rw [raw,lintegral_dirac' _ hf,lintegral_dirac' _ (show Measurable (fun p => f (a.row 0 p)) from hf.comp (a.measurable_row 0))]
    rfl
  | succ k ih =>
    rw [raw_step _ hf,raw_step _ (show Measurable (fun p => f (a.row (k+1) p)) from hf.comp (a.measurable_row _))]
    have eq (H : Atom X → ℝ≥0∞) : (∫⁻ z, H z ∂μ) = ∫⁻ z, H (a.atom z) ∂μ := by
      rw [← lintegral_map_equiv,a.invariant]
    refine (eq _).trans ?_
    refine lintegral_congr fun z => ?_
    simp only [row_push]
    exact ih (hf.comp (measurable_push measurable_const measurable_id))

theorem simplex_transport (k : ℕ) (t : ℝ) {f : Path X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂simplex μ k (a.clock t)) = ∫⁻ p, f (a.row k p) ∂simplex μ k t := by
  simp only [simplex,← lintegral_indicator (measurable_before _ _)]
  rw [a.raw_transport k (hf.indicator (measurable_before _ _))]
  apply lintegral_congr
  intro p
  by_cases hp : before k t p
  · rw [indicator_of_mem ((a.before_iff ..).mpr hp),indicator_of_mem hp]
  rw [indicator_of_notMem ((a.before_iff ..).not.mpr hp),indicator_of_notMem hp]

omit [Zero X] [SigmaFinite μ] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem mecke (hN : SatisfiesMecke N P μ) :
    SatisfiesMecke (N.map a.atom) P μ := by
  simpa only [a.invariant] using satisfiesMecke_map hN a.atom

theorem I_transport (k : ℕ) (t : ℝ) (F : Path X → ℝ) {m : Env X}
    (hm : finitize μ m = m) (hm' : finitize μ (m.map a.atom) = m.map a.atom) :
    I μ k (a.clock t) F (m.map a.atom) = I μ k t (F ∘ a.row k) m := by
  induction k generalizing t F with
  | zero => rfl
  | succ k ih =>
    have he (z : Atom X) :
        step μ k (a.clock t) F (a.atom z) (m.map a.atom) =
          step μ k t (F ∘ a.row (k+1)) z m := by
      by_cases hz : z.1 < t
      · rw [step_lt (show (a.atom z).1 < a.clock t by rw [a.time]; exact a.mono hz),
          step_lt hz,a.time,ih]
        rfl
      rw [step_not_lt (show ¬(a.atom z).1 < a.clock t by rw [a.time,a.mono.lt_iff_lt]; exact hz),
        step_not_lt hz]
    have eq (H : Atom X → ℝ) : (∫ z, H z ∂μ) = ∫ z, H (a.atom z) ∂μ := by
      rw [← integral_map_equiv,a.invariant]
    rw [I_succ,I_succ,hm,hm']
    unfold compInt
    rw [integral_map_equiv,eq (fun z => step μ k (a.clock t) F z (m.map a.atom))]
    simp only [he]

omit [IsSFiniteKernel N] in
theorem I_transport_ae (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ) (F : Path X → ℝ) :
    (fun ω => I μ k (a.clock t) F ((N.map a.atom) ω)) =ᵐ[P]
      fun ω => I μ k t (F ∘ a.row k) (N ω) := by
  filter_upwards [ae_finitize_eq hN,ae_finitize_eq (a.mecke hN)] with ω hw hw'
  rw [Kernel.map_apply _ a.atom.measurable] at hw' ⊢
  exact a.I_transport k t F hw hw'

end ClockMap
end NonlinearEW.Ordered
