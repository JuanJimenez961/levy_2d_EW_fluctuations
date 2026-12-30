import NonlinearEW.CorrectionEnergyBase

/-! Removal of the exact geometric lower cutoffs used in `secondSequence`. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)

lemma kept_eventually (α β : ℝ) (hb : 0 < b) (δ : ℝ) (z y : Z) :
    ∀ᶠ n in atTop, kept D α β (Cutoff.level b n) b δ z y = kept D α β 0 b δ z y := by
  have h (w : ℝ) : ∀ᶠ n in atTop, w ∈ Ioc (Cutoff.level b n) b ↔ w ∈ Ioc 0 b := by
    by_cases hw : 0 < w
    · filter_upwards [(Cutoff.level_zero b).eventually_lt_const hw] with n hn
      simp [hw,hn]
    filter_upwards with n
    have hn : ¬ Cutoff.level b n < w := fun h => hw ((Cutoff.level_pos hb n).trans h)
    simp [hw,hn]
  filter_upwards [h z.2.2,h y.2.2] with n hz hy
  simp only [kept,K,link,delay,q,Stein.product,mark,weight,indicator,hz,hy]

lemma kept_sq_le (ha : 0 ≤ a) (α β b δ : ℝ) (z y : Z) :
    (kept D α β a b δ z y)^2 ≤ (kept D α β 0 b δ z y)^2 := by
  rcases kept_nested D ha α β b δ z y with he|he
  · rw [he,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · exact le_of_eq (congrArg (· ^ 2) he)

include hα h₂ hβ hM

lemma keptMass_band_integrable (ha : 0 ≤ a) :
    Integrable (fun v : Z × Z => (kept D α β a (ceiling α M) (gap α) v.1 v.2)^2)
      ((intensity 2 α).prod (intensity 2 α)) := by
  refine (keptMass_integrable D hα h₂ hβ hM).mono'
    ((kept_meas D ..).pow_const 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact kept_sq_le D ha α β (ceiling α M) (gap α) v.1 v.2

theorem keptMass_band_limit :
    Tendsto (fun n => ∫ v : Z × Z,
      (kept D α β (Cutoff.level (ceiling α M) n) (ceiling α M) (gap α) v.1 v.2)^2
        ∂(intensity 2 α).prod (intensity 2 α)) atTop (𝓝 (keptMass D α β M)) := by
  have hb : 0 < ceiling α M := mul_pos (zero_lt_one.trans_le hM) (cutoff_pos hα h₂)
  have hi := keptMass_integrable D hα h₂ hβ hM
  rw [keptMass,← integral_prod _ hi]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall fun n => (keptMass_band_integrable D hα h₂ hβ hM
      (Cutoff.level_pos hb n).le).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_of_all _ fun v => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact kept_sq_le D (Cutoff.level_pos hb n).le α β (ceiling α M) (gap α) v.1 v.2
  · refine ae_of_all _ fun v => tendsto_const_nhds.congr' ?_
    filter_upwards [kept_eventually D α β hb (gap α) v.1 v.2] with n hn
    exact congrArg (· ^ 2) hn.symm

end NonlinearEW.Sharp.Expansion
