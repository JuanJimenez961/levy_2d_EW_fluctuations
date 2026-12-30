import NonlinearEW.OrderedInsertion

/-!
# Add-one differences of the positive solution

After insertion, Möbius inversion isolates exactly one random product.
Taking the mean recovers the deterministic heat product on the selected
subrow. The extra atoms may be any deterministic collection in strict
time order, even on intensity-null subsets of space-time.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
open NonlinearEW.Positive (subrow bits delta delta_inversion)

lemma delta_of_subsets (f a : Finset ℕ → ℝ) {S : Finset ℕ}
    (h : ∀ J ⊆ S, f J = ∑ U ∈ J.powerset, a U) : delta f S = a S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he := (delta_inversion f S).trans (h S Finset.Subset.rfl)
    have hs : S ∈ S.powerset := mem_powerset.mpr Finset.Subset.rfl
    rw [← Finset.sum_erase_add _ _ hs,← Finset.sum_erase_add _ a hs] at he
    have he' : (∑ U ∈ S.powerset.erase S, delta f U) = ∑ U ∈ S.powerset.erase S, a U := by
      refine Finset.sum_congr rfl ?_
      intro U hu
      have h₁ := mem_powerset.mp (mem_erase.mp hu).2
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨h₁,(mem_erase.mp hu).1⟩)
        (fun V hv => h V (hv.trans h₁))
    rw [he'] at he
    exact add_left_cancel he

lemma sizes_selected {X : Type} [Zero X] (w : ℝ → ℝ≥0∞) (n : ℕ) (p : Path X)
    (a : NonlinearEW.Positive.Bits) :
    sizes w (subrow n p a) (range (NonlinearEW.Positive.selected n a).card) =
      sizes w p (NonlinearEW.Positive.selected n a) := by
  induction n generalizing p a with
  | zero => simp [NonlinearEW.Positive.selected,sizes]
  | succ n ih =>
    unfold sizes
    rw [NonlinearEW.Positive.prod_selected_succ,NonlinearEW.Positive.card_selected_succ,subrow]
    split
    · rw [prod_range_succ',NonlinearEW.Positive.push_zero]
      exact congrArg (· * w (p 0).2.2) (ih (rest p) (rest a))
    · rw [mul_one]
      exact ih (rest p) (rest a)

variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {p : Path (Fin d → ℝ)}

lemma heatProduct_eq (q : ℝ × (Fin d → ℝ)) (hp : between s n q.1 p) :
    heatProduct w s g n q p = traces heat g n q p * sizes w p (range n) := by
  induction n generalizing p q with
  | zero => simp [heatProduct,traces,sizes]
  | succ n ih =>
    have h : sizes w p (range (n+1)) =
        sizes w (rest p) (range n) * w (p 0).2.2 := Finset.prod_range_succ' _ _
    rw [heatProduct,traces,ih _ hp.2,h]
    unfold link
    rw [ite_eq_left (And.intro hp.1.1 hp.1.2)]
    ring

lemma heatProduct_subrow (q : ℝ × (Fin d → ℝ)) (hp : between s n q.1 p) {J : Finset ℕ}
    (hj : J ⊆ range n) :
    heatProduct w s g J.card q (subrow n p (bits J)) =
      traces heat g J.card q (subrow n p (bits J)) * sizes w p J := by
  have h := sizes_selected w n p (bits J)
  rw [NonlinearEW.Positive.selected_bits hj] at h
  rw [heatProduct_eq q (between_selection hp hj),h]

lemma heatProduct_finite (h₀ : ∀ v, w v ≠ ∞) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hp : between s n q.1 p) :
    heatProduct w s g n q p ≠ ∞ := by
  induction n generalizing p q with
  | zero => exact hf _ hq
  | succ n ih =>
    rw [heatProduct,link,ite_eq_left (And.intro hp.1.1 hp.1.2)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (h₀ _) ENNReal.ofReal_ne_top)
      (ih _ hp.1.1.le hp.2)

lemma coefficient_meas (hw : Measurable w) (hg : Measurable g)
    (q : ℝ × (Fin d → ℝ)) (J : Finset ℕ) :
    Measurable fun ω => coefficient heat w s g c (N ω) n q p J :=
  (visits_measurable measurable_heat hw hg s c J.card q (subrow n p (bits J))).mul_const _

lemma coefficient_mean (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hp : between s n q.1 p) {J : Finset ℕ}
    (hj : J ⊆ range n) :
    (∫⁻ ω, coefficient heat w s g c (N ω) n q p J ∂P) =
      heatProduct w s g J.card q (subrow n p (bits J)) :=
  (mean_coefficient hN isTransitionDensity_heat hw hg hc hm q hq hp hj).trans
    (heatProduct_subrow q hp hj).symm

theorem D_profile (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (h₀ : ∀ v, w v ≠ ∞) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hp : between s n q.1 p) :
    ∀ᵐ ω ∂P, ∀ J ⊆ range n,
      D (profileVersion α w s g c q) J p (N ω) =
        (coefficient heat w s g c (N ω) n q p J).toReal := by
  let μ := intensity d α
  have hfin : ∀ᵐ ω ∂P, ∀ j, N ω (finPart μ j) ≠ ∞ :=
    ae_all_iff.mpr fun j => (ae_count_lt_top hN (measurableSet_finPart _ _)
      (measure_finPart_ne_top _ _)).mono fun _ h => h.ne
  have ha : ∀ᵐ ω ∂P, ∀ J ⊆ range n, coefficient heat w s g c (N ω) n q p J ≠ ∞ := by
    refine ae_all_iff.mpr fun J => ?_
    by_cases hj : J ⊆ range n
    · have he := coefficient_mean hN hw hg hc hm q hq hp hj
      have hlt := heatProduct_finite h₀ hf q hq (between_selection hp hj)
      exact (ae_lt_top (coefficient_meas hw hg.measurable q J)
        (he.trans_ne hlt)).mono fun _ h _ => h.ne
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [hfin,ha] with ω hω hJ
  intro J hj
  unfold D
  apply delta_of_subsets
  intro U hu
  have he : ∀ j, (N ω + additions p U) (finPart μ j) ≠ ∞ := by
    intro j
    rw [add_apply]
    exact ENNReal.add_ne_top.mpr ⟨hω _,measure_ne_top _ _⟩
  change (sol heat w s g c (finitize μ (N ω + additions p U)) q).toReal = _
  rw [finitize_apply_of_ne_top μ he,insertion measurable_heat hw hg.measurable c (N ω) q hp
    (hu.trans hj),ENNReal.toReal_sum]
  exact fun V hv => hJ _ ((mem_powerset.mp hv).trans (hu.trans hj))

theorem expectedD_profile (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (h₀ : ∀ v, w v ≠ ∞) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hp : between s n q.1 p)
    {J : Finset ℕ} (hj : J ⊆ range n) :
    expectedD N P (profileVersion α w s g c q) J p =
      heatKernel w s g J.card q (subrow n p (bits J)) := by
  have h := D_profile hN hw hg hc hm h₀ hf q hq hp
  have he := coefficient_mean hN hw hg hc hm q hq hp hj
  have hlt := heatProduct_finite h₀ hf q hq (between_selection hp hj)
  have hme := coefficient_meas (N:=N) (p:=p) (n:=n) (s:=s) (c:=c) hw hg.measurable q J
  refine (integral_congr_ae (h.mono fun _ h => h J hj)).trans ?_
  exact (integral_toReal hme.aemeasurable (ae_lt_top hme (he.trans_ne hlt))).trans
    (congrArg ENNReal.toReal he)

end NonlinearEW.Ordered
