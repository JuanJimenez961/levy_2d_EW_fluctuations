import NonlinearEW.OrderedInsert
import NonlinearEW.PositiveSelection

/-!
# Products of transition densities across selected visits

The functions below exclude the sizes of the selected jumps. For a
strictly ordered path their expectation is the product of the deterministic
transition densities across the same gaps. Each conditioning step follows
from the Mecke identity on the latest time interval.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits)
attribute [local irreducible] sol
variable {X : Type} [MeasurableSpace X] [Zero X] [MeasurableSingletonClass X]
  {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞}
  {s t c : ℝ} {n : ℕ} {p : Path X}

def between (s : ℝ) : ℕ → ℝ → Path X → Prop
  | 0, _, _ => True
  | n+1, t, p => (p 0).1 ∈ Ioo s t ∧ between s n (p 0).1 (rest p)

omit [MeasurableSpace X] [Zero X] [MeasurableSingletonClass X] in
lemma between_mono {u : ℝ} (h : between s n t p) (ht : t ≤ u) : between s n u p := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨⟨h.1.1,h.1.2.trans_le ht⟩,h.2⟩

omit [MeasurableSpace X] [Zero X] [MeasurableSingletonClass X] in
lemma between_at (h : between s n t p) {i : ℕ} (hi : i < n) : (p i).1 ∈ Ioo s t := by
  induction n generalizing p t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      have e := ih h.2 (Nat.lt_of_succ_lt_succ hi)
      exact ⟨e.1,e.2.trans h.1.2⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
lemma between_selection (h : between s n t p) {J : Finset ℕ} (hj : J ⊆ Finset.range n) :
    between s J.card t (subrow n p (bits J)) := by
  have he (a : NonlinearEW.Positive.Bits) :
      between s (NonlinearEW.Positive.selected n a).card t (subrow n p a) := by
    clear hj
    induction n generalizing t p a with
    | zero => simp [NonlinearEW.Positive.selected,between]
    | succ n ih =>
      rw [NonlinearEW.Positive.card_selected_succ,subrow]
      split
      · exact ⟨h.1,ih h.2 _⟩
      · exact between_mono (ih h.2 _) h.1.2.le
  simpa only [NonlinearEW.Positive.selected_bits hj] using he (bits J)

omit [MeasurableSpace X] [Zero X] [MeasurableSingletonClass X] in
theorem between_zero_iff : between 0 n t p ↔
    NonlinearEW.Positive.descending n t (fun i => (p i).1) := by
  induction n generalizing p t with
  | zero => simp [between,NonlinearEW.Positive.descending]
  | succ n ih =>
    rw [between,NonlinearEW.Positive.descending,ih]
    rfl

/-- Product of the random propagators between the visits and endpoints. -/
def visits (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (s : ℝ)
    (g : ℝ × X → ℝ≥0∞) (c : ℝ) (m : Env X) : ℕ → ℝ × X → Path X → ℝ≥0∞
  | 0,q,_ => sol ρ w s g c m q
  | n+1,q,p =>
      visits ρ w s g c m n ((p 0).1,(p 0).2.1) (rest p) *
        sol ρ w (p 0).1 (kprof ρ (p 0).1 (p 0).2.1) c m q

/-- The corresponding deterministic product, without mark factors. -/
def traces (ρ : ℝ → X → X → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞) :
    ℕ → ℝ × X → Path X → ℝ≥0∞
  | 0,q,_ => g q
  | n+1,q,p => traces ρ g n ((p 0).1,(p 0).2.1) (rest p) *
      ρ (q.1-(p 0).1) q.2 (p 0).2.1

omit [Zero X] in
lemma visits_past (w : ℝ → ℝ≥0∞) (c : ℝ) (m : Env X) (n : ℕ) (q : ℝ × X)
    (h : between s n q.1 p) (z : Atom X) (hz : q.1 ≤ z.1) :
    visits ρ w s g c (m + Measure.dirac z) n q p = visits ρ w s g c m n q p := by
  induction n generalizing q p with
  | zero => exact sol_add_dirac ρ w s g c m z q hz
  | succ n ih =>
    rw [visits,visits,sol_add_dirac ρ w _ _ c m z q hz,
      ih ((p 0).1,(p 0).2.1) h.2 (h.1.2.le.trans hz)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
  {lam : Measure X} {ν : Measure ℝ} [SFinite lam] [SFinite ν]

omit [Zero X] [MeasurableSingletonClass X] in
lemma visits_measurable
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g)
    (s c : ℝ) (n : ℕ) (q : ℝ × X) (p : Path X) :
    Measurable fun ω => visits ρ w s g c (N ω) n q p := by
  induction n generalizing p q with
  | zero =>
    rw [show (fun ω => visits ρ w s g c (N ω) 0 q p) = fun ω => sol ρ w s g c (N ω) q from rfl]
    have hq : Measurable fun ω : Ω => (q,ω) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_sol_kernel ρ w s g hρ hw hg c N).comp hq
  | succ n ih =>
    have hq : Measurable fun ω : Ω => (q,ω) := measurable_const.prodMk measurable_id
    have h := (measurable_sol_kernel ρ w (p 0).1 _ hρ hw
      (measurable_kprof ρ hρ (p 0).1 (p 0).2.1) c N).comp hq
    simp only [visits]
    exact (ih ((p 0).1,(p 0).2.1) (rest p)).mul h

omit [Zero X] in
theorem mean_visits (hN : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam s g)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (q : ℝ × X) (hq : s ≤ q.1) (h : between s n q.1 p) :
    (∫⁻ ω, visits ρ w s g c (N ω) n q p ∂P) = traces ρ g n q p := by
  induction n generalizing q p with
  | zero => exact lintegral_sol ρ w s g hN hρ hw hg hc hm q hq
  | succ n ih =>
    let z := p 0
    let r := (z.1,z.2.1)
    let H := fun m => visits ρ w s g c m n r (rest p)
    have hH : Measurable (fun ω => H (N ω)) :=
      visits_measurable hρ.measurable hw hg.measurable s c n r (rest p)
    have he := lintegral_mul_sol ρ w z.1 (kprof ρ z.1 z.2.1) hN hρ hw
      (isHarmonic_kprof ρ hρ _ _) hc hm H hH
      (fun ω u hu => visits_past w c (N ω) n r h.2 u hu.le) q h.1.2.le
    exact he.trans (congrArg (· * kprof ρ z.1 z.2.1 q) (ih r h.1.1.le h.2))

end NonlinearEW.Ordered
