import NonlinearEW.OrderedPAM
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Absolute convergence and duality of the finite-mass PAM expansion

The estimates used here also justify insertion of an arbitrary fixed
exponential factor per visit in the absolute first-moment series.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

lemma factorial_summable (r : ℝ) {u : ℝ≥0∞} (hu : u ≠ ∞) :
    (∑' n : ℕ, ENNReal.ofReal (r^n / n.factorial) * u) ≠ ∞ := by
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (Real.summable_pow_div_factorial r).tsum_ofReal_ne_top hu

theorem weighted_heat_summable (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hf : g q ≠ ∞) (r : ℝ) (hr : 0 ≤ r) :
    (∑' n : ℕ, ENNReal.ofReal r ^ n *
      ∫⁻ p, ‖heatKernel w s g n q p‖ₑ ∂simplex (intensity d α) n q.1) ≠ ∞ := by
  refine ne_top_of_le_ne_top (factorial_summable (r*c*(q.1-s)) hf) (tsum_le_tsum fun n => ?_)
  rw [heat_first hw hg hm n q hf,← mul_assoc,← timeMass_eq (mul_nonneg hr hc) hq n,
    timeMass,timeMass,ENNReal.ofReal_mul hr,mul_pow]
  simp only [mul_assoc,le_refl]

theorem term_summable (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hf : g q ≠ ∞) :
    (∑' j, ∫⁻ ω, ‖term α w s g j q (N ω)‖ₑ ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top (factorial_summable (2*c*(q.1-s)) hf) (tsum_le_tsum fun n => ?_)
  rw [← timeMass_eq (mul_nonneg (by norm_num) hc) hq n]
  exact term_bound hN hw hg hm n q hf

section
variable {A : Type*} [MeasurableSpace A] {ν : Measure A} {f : ℕ → A → ℝ}

lemma summable_ae (hm : ∀ n, Measurable (f n))
    (hs : (∑' j, ∫⁻ a, ‖f j a‖ₑ ∂ν) ≠ ∞) :
    ∀ᵐ a ∂ν, Summable (fun j => ‖f j a‖) := by
  apply summable_norm_of_tsum_eLpNorm_ne_top (le_refl (1:ℝ≥0∞))
  simp_rw [fun j => eLpNorm_one_eq_lintegral_eNorm ((hm j).aestronglyMeasurable (μ:=ν))]
  exact hs

lemma summable_mul_bound {Y : A → ℝ} {B : ℝ}
    (hs : (∑' j, ∫⁻ a, ‖f j a‖ₑ ∂ν) ≠ ∞) (hy : ∀ a, |Y a| ≤ B) :
    (∑' j, ∫⁻ a, ‖f j a * Y a‖ₑ ∂ν) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=B)) hs) ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro a
  dsimp only
  rw [eNorm_mul,mul_comm,Real.eNorm_eq_ofReal_abs (Y a)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hy a)) le_rfl

end

theorem expansion_L1 (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hf : ∀ q, s ≤ q.1 → g q ≠ ∞) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Tendsto (fun n => ∫⁻ ω, ‖(sol heat w s g c (N ω) q).toReal -
      ∑ j ∈ Finset.range n, I (intensity d α) j q.1 (heatKernel w s g j q) (N ω)‖ₑ ∂P)
        atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal
    (Real.summable_pow_div_factorial (2*c*(q.1-s))).tendsto_atTop_zero
  rw [ENNReal.ofReal_zero] at h
  have h' := ENNReal.Tendsto.mul_const h (Or.inr (hf q hq))
  rw [zero_mul] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => zero_le) (fun n => expansion_error hN hw hg hc hm hf n q hq)

/-- Absolute convergence almost surely on the original probability space. -/
theorem expansion_ae (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hf : ∀ q, s ≤ q.1 → g q ≠ ∞) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    ∀ᵐ ω ∂P, HasSum
      (fun n => I (intensity d α) n q.1 (heatKernel w s g n q) (N ω))
      (sol heat w s g c (N ω) q).toReal := by
  let K := fun n ω => term α w s g n q (N ω)
  let U := fun ω => (sol heat w s g c (N ω) q).toReal
  let e := fun n ω => U ω - ∑ j ∈ Finset.range n, K j ω
  have mk (n) : Measurable (K n) :=
    (measurable_term hw hg.measurable s α n).comp (measurable_const.prodMk N.measurable)
  have mu : Measurable U :=
    ((measurable_sol_kernel heat w s g measurable_heat hw hg.measurable c N).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal
  have me (n) : Measurable (e n) := mu.sub (Finset.measurable_sum _ (fun j _ => mk j))
  have he : (∑' n, ∫⁻ ω, ‖e n ω‖ₑ ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top (factorial_summable (2*c*(q.1-s)) (hf q hq))
      (tsum_le_tsum fun n => expansion_error hN hw hg hc hm hf n q hq)
  filter_upwards [summable_ae mk (term_summable hN hw hg hc hm q hq (hf q hq)),
    summable_ae me he] with ω hk he'
  refine (hasSum_iff_tendsto_nat_of_summable_norm hk).mpr ?_
  have h := (tendsto_const_nhds (x:=U ω)).sub (he'.of_norm.tendsto_atTop_zero)
  rw [sub_zero] at h
  exact h.congr (fun n => sub_sub_cancel _ _)

/-- The infinite series paired with an arbitrary bounded observable. -/
theorem expansion_duality (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hf : ∀ q, s ≤ q.1 → g q ≠ ∞) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1)
    {H : Env (Fin d → ℝ) → ℝ} (hH : Measurable H) {B : ℝ} (hB : ∀ m, |H m| ≤ B) :
    (∫ ω, (sol heat w s g c (N ω) q).toReal * H (N ω) ∂P) =
      ∑' j, ∫ p, heatKernel w s g j q p * expectedD N P H (Finset.range j) p
        ∂simplex (intensity d α) j q.1 := by
  let K := fun j ω => term α w s g j q (N ω)
  let F := fun j ω => K j ω * H (N ω)
  have h₁ : ∀ j, AEStronglyMeasurable (F j) P := fun j =>
    (((measurable_term hw hg.measurable s α j).comp
      (measurable_const.prodMk N.measurable)).mul (hH.comp N.measurable)).aestronglyMeasurable
  have h₂ := summable_mul_bound (f:=K) (Y:=fun ω => H (N ω))
    (term_summable hN hw hg hc hm q hq (hf q hq)) (fun _ => hB _)
  refine Eq.trans (integral_congr_ae ?_) ((integral_tsum h₁ h₂).trans ?_)
  · filter_upwards [expansion_ae hN hw hg hc hm hf q hq] with ω hω
    exact (hω.mul_right _).tsum_eq.symm
  · exact tsum_congr fun j => duality hN (measurable_heatKernel_at hw hg.measurable s j q)
      (heat_integrable hw hg hm j q (hf q hq)) hH hB

end NonlinearEW.Ordered
