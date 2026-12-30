import NonlinearEW.OrderedDiscrepancy

/-!
# Summation of the comparison identity

The finite remainder is summable in the truncation index. In particular
it tends to zero, giving equality of the two absolutely converging series.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}
attribute [local irreducible] mixedTerm dualTerm

lemma summable_of_enorm_bound {f : ℕ → ℝ} {M : ℕ → ℝ≥0∞}
    (hm : (∑' n, M n) ≠ ∞) (hf : ∀ n, ‖f n‖ₑ ≤ M n) : Summable f := by
  have he := ne_top_of_le_ne_top hm (tsum_le_tsum hf)
  have hs := ENNReal.summable_toReal he
  simp only [toReal_eNorm] at hs
  exact summable_norm_iff.mp hs

theorem HeatData.weighted_timeMass (h : HeatData α w s g c)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (r : ℝ) (hr : 0 ≤ r) :
    (∑' n, ENNReal.ofReal r ^ n * (timeMass s c n q.1 * g q)) ≠ ∞ := by
  have he := weighted_heat_summable h.meas h.harmonic h.nonneg h.mass q hq (h.finite q hq) r hr
  simp_rw [fun n => heat_first h.meas h.harmonic h.mass n q (h.finite q hq)] at he
  exact he

lemma HeatData.mixed_majorant (h : HeatData α w s g c)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (B : ℝ) :
    (∑' n, 4^n * ENNReal.ofReal B * (timeMass s c n q.1 * g q)) ≠ ∞ := by
  have he := h.weighted_timeMass q hq 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at he
  simp_rw [mul_comm _ (ENNReal.ofReal B),mul_assoc (ENNReal.ofReal B)]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top he

theorem HeatData.mixedTerm_summable (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Summable (fun n => mixedTerm N P α w s g c H χ n q) :=
  summable_of_enorm_bound (h.mixed_majorant q hq B) (fun n => h.mixedTerm_bound hN hb hχ n q hq)

theorem HeatData.discrepancy_summable (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Summable (fun n => discrepancy N P α w s g c H χ n q) :=
  summable_of_enorm_bound (h.mixed_majorant q hq B)
    (fun n => h.discrepancy_bound hN hH hb hχ n q hq)

omit [IsSFiniteKernel N] in
lemma HeatData.dualTerm_summable (h : HeatData α w s g c)
    (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Summable (fun n => dualTerm N P α w s g H χ n q) := by
  have he := h.weighted_timeMass q hq 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at he
  have hm := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=B)) he
  rw [← ENNReal.tsum_mul_left] at hm
  refine summable_of_enorm_bound hm ?_
  intro n
  rw [← mul_assoc,mul_comm (ENNReal.ofReal B),← two_pow_bound,← h.raw_heat_mass,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold dualTerm
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono (dual_bound hb hχ n q))

theorem HeatData.comparison_series (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∑' n, dualTerm N P α w s g H χ n q) = ∑' n, mixedTerm N P α w s g c H χ n q := by
  have ha := h.mixedTerm_summable hN hb hχ q hq
  have hc := h.dualTerm_summable (N:=N) (P:=P) hb hχ q hq
  have hd := (h.discrepancy_summable hN hH hb hχ q hq).tendsto_atTop_zero
  have he := tendsto_nhds_unique (ha.sub hc).hasSum.tendsto_sum_nat hd
  rw [ha.tsum_sub hc] at he
  exact (sub_eq_zero.mp he).symm

end NonlinearEW.Ordered
