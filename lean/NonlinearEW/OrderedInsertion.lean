import NonlinearEW.OrderedSelection

/-!
# Insertion formula for any finite collection of ordered jumps

The coefficients are the products of the random transition densities over
the selected gaps and the selected mark weights. The theorem is pathwise
for every s-finite background configuration.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits)
open Finset
attribute [local irreducible] sol
variable {X : Type} [MeasurableSpace X] [Zero X] [MeasurableSingletonClass X]
  {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞}
  {s t c : ℝ} {n : ℕ} {p : Path X}

def sizes (w : ℝ → ℝ≥0∞) (p : Path X) (J : Finset ℕ) := ∏ i ∈ J, w (p i).2.2

def coefficient (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (s : ℝ)
    (g : ℝ × X → ℝ≥0∞) (c : ℝ) (m : Env X) (n : ℕ) (q : ℝ × X)
    (p : Path X) (J : Finset ℕ) : ℝ≥0∞ :=
  visits ρ w s g c m J.card q (subrow n p (bits J)) * sizes w p J

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Zero X] in
lemma sizes_shift (w : ℝ → ℝ≥0∞) (p : Path X) (J : Finset ℕ) :
    sizes w p (shift J) = sizes w (rest p) J :=
  Finset.prod_image Nat.succ_injective.injOn

omit [MeasurableSingletonClass X] in
lemma coefficient_skip (m : Env X) (q : ℝ × X) (J : Finset ℕ) :
    coefficient ρ w s g c m (n+1) q p (shift J) =
      coefficient ρ w s g c m n q (rest p) J := by
  rw [coefficient,shift_card,subrow_skip,sizes_shift]
  rfl

omit [MeasurableSingletonClass X] in
lemma coefficient_keep (m : Env X) (q : ℝ × X) (J : Finset ℕ) :
    coefficient ρ w s g c m (n+1) q p (insert 0 (shift J)) =
      w (p 0).2.2 * coefficient ρ w s g c m n ((p 0).1,(p 0).2.1) (rest p) J *
        sol ρ w (p 0).1 (kprof ρ (p 0).1 (p 0).2.1) c m q := by
  have he : sizes w p (insert 0 (shift J)) = w (p 0).2.2 * sizes w p (shift J) :=
    Finset.prod_insert (shift_nonzero J)
  rw [coefficient,card_insert_of_notMem (shift_nonzero J),shift_card,subrow_keep,he,
    sizes_shift,visits,NonlinearEW.Positive.push_zero,NonlinearEW.Positive.rest_push,coefficient]
  ring

omit [MeasurableSingletonClass X] in
lemma expand_skip (m : Env X) (q : ℝ × X) (T : Finset ℕ) :
    (∑ J ∈ (shift T).powerset, coefficient ρ w s g c m (n+1) q p J) =
      ∑ J ∈ T.powerset, coefficient ρ w s g c m n q (rest p) J := by
  rw [sum_powerset_shift]
  exact Finset.sum_congr rfl fun J _ => coefficient_skip m q J

omit [MeasurableSingletonClass X] in
lemma expand_keep (m : Env X) (q : ℝ × X) (T : Finset ℕ) :
    (∑ J ∈ (shift T).powerset, coefficient ρ w s g c m (n+1) q p (insert 0 J)) =
      w (p 0).2.2 *
        (∑ J ∈ T.powerset, coefficient ρ w s g c m n ((p 0).1,(p 0).2.1) (rest p) J) *
        sol ρ w (p 0).1 (kprof ρ (p 0).1 (p 0).2.1) c m q := by
  rw [sum_powerset_shift,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun J _ => coefficient_keep m q J

/-- Exact insertion formula with a prescribed set of added atoms. -/
theorem insertion
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ)
    (m : Env X) [SFinite m] (q : ℝ × X)
    (hp : between s n q.1 p) {S : Finset ℕ} (hs : S ⊆ range n) :
    sol ρ w s g c (m + additions p S) q =
      ∑ J ∈ S.powerset, coefficient ρ w s g c m n q p J := by
  induction n generalizing q p S with
  | zero =>
    have he : S = ∅ := by simpa using hs
    simp [he,coefficient,visits,sizes]
  | succ n ih =>
    obtain ⟨T,hT,hS|hS⟩ := split_subset hs
    · rw [hS,additions_shift,expand_skip]
      exact ih q (between_mono hp.2 hp.1.2.le) hT
    · have he : ∀ i ∈ T, (rest p i).1 ≤ (p 0).1 :=
        fun _ hi => (between_at hp.2 (mem_range.mp (hT hi))).2.le
      rw [hS,sum_powerset_insert (shift_nonzero T),expand_skip,expand_keep,
        additions_insert (shift_nonzero T),additions_shift,add_comm (Measure.dirac _),
        ← add_assoc,sol_insert hρ hw hg c _ (p 0) hp.1.1 q hp.1.2,
        sol_earlier m (rest p) he c q,ih q (between_mono hp.2 hp.1.2.le) hT,
        ih ((p 0).1,(p 0).2.1) hp.2 hT]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N]
  {lam : Measure X} {ν : Measure ℝ} [SFinite lam] [SFinite ν]

/-- Mean of every coefficient in the insertion formula. -/
theorem mean_coefficient (hN : SatisfiesMecke N P ((volume : Measure ℝ).prod (lam.prod ν)))
    (hρ : IsTransitionDensity ρ lam) (hw : Measurable w) (hg : IsHarmonic ρ lam s g)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (q : ℝ × X) (hq : s ≤ q.1) (hp : between s n q.1 p) {J : Finset ℕ}
    (hJ : J ⊆ range n) :
    (∫⁻ ω, coefficient ρ w s g c (N ω) n q p J ∂P) =
      traces ρ g J.card q (subrow n p (bits J)) * sizes w p J := by
  rw [show (fun ω => coefficient ρ w s g c (N ω) n q p J) =
    fun ω => visits ρ w s g c (N ω) J.card q (subrow n p (bits J)) * sizes w p J from rfl,
    lintegral_mul_const _ (visits_measurable hρ.measurable hw hg.measurable s c _ _ _),
    mean_visits hN hρ hw hg hc hm q hq (between_selection hp hJ)]

end NonlinearEW.Ordered
