import NonlinearEW.BiasBand
import NonlinearEW.BiasGaussian

/-! Removal of both mark cutoffs and the Wasserstein lower bound. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable {u v R c : ℝ} (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 2 ≤ M)
  (hl : M^(2-α) ≤ 2) (hu : 0 < u) (hs : 6*(variance D:ℝ)*u^2 ≤ 1)
  (hr : u*(R+R) ≤ 1) (hv : 0 < variance D)

include hN hα h₂ hβ hM hl hu hs hr hv in
lemma full_lower (hc : 0 < c) (he : u*loss D ≤ gain D c/2)
    (hf : fluctScale α β ≤ 1)
    (hd : 2-α ≤ g α (strength α β) → ∀ᶠ a in 𝓝[>] 0,
      c*g α (strength α β) ≤ onBand D N P α β a M R) :
    witness D c u * (2-α+g α (strength α β)) - escape D α β (M*Stein.cutoff α) ≤
      ∫ ω, normalized (variance D) u (D.fluctuation N α β ω) ∂P := by
  have hi : Tendsto invLevel atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  have hcut := mul_pos (by linarith : 0 < M) (cutoff_pos hα h₂)
  have heb := hi.eventually (band_lower D hN hα h₂ hβ hM hl hu hs hr hv hc he hf hd)
  have hF := unit_lip (variance D).coe_nonneg hs
  apply ge_of_tendsto (fullCut_limit D hN hα h₂ hβ hF)
  filter_upwards [heb,tendsto_invLevel.eventually_lt_const hcut] with k hk hb
  have h₁ := (lip_compare (fullCut_int D hN hα hβ.le k)
    (Y_int D hN hα h₂ hβ (invLevel_pos k) hb.le) hF).trans
      (fullCut_error D hN hα h₂ hβ hb.le)
  exact sub_le_iff_le_add.mpr (hk.trans (by linarith only [(abs_le.mp h₁).1]))

include hN hα h₂ hβ hu hs hv in
lemma witness_lower {L : ℝ}
    (h : L ≤ ∫ ω, normalized (variance D) u (D.fluctuation N α β ω) ∂P) :
    ENNReal.ofReal L ≤
      wassersteinOne (P.map (D.fluctuation N α β)) (gaussianReal 0 (variance D)) := by
  have hm : Measurable (D.fluctuation N α β) := by
    rw [← D.normalization]
    exact D.data.normalized_meas
  have hi : Integrable (D.fluctuation N α β) P := by
    rw [← D.normalization]
    exact D.data.normalized_int hN hα h₂ hβ.le
  have hm' : IsProbabilityMeasure (P.map (D.fluctuation N α β)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi' := (integrable_map_measure measurable_id.aestronglyMeasurable
    hm.aemeasurable).mpr hi
  have hF := unit_lip (variance D).coe_nonneg hs
  refine le_trans ?_ (lipschitz_integral_le_wassersteinOne hF
    ((H_int hu hi' _).div_const _) ((H_int hu (gaussian_int _) _).div_const _))
  rw [integral_map hm.aemeasurable hF.continuous.aestronglyMeasurable,
    normalized_zero hv hu,sub_zero]
  exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))

lemma choose_mark {L : ℝ} (hL : 0 < L) :
    ∃ M : ℝ, 2 ≤ M ∧ escapeCost D / M < L/2 := by
  let M := 2 + escapeCost D / (L/2)
  have hM : 2 ≤ M := le_add_of_nonneg_right (div_nonneg (escapeCost_nn D) (half_pos hL).le)
  refine ⟨M,hM,(div_lt_iff₀' (by linarith : 0 < M)).mpr ?_⟩
  unfold M
  rw [add_mul,div_mul_cancel₀ _ (half_pos hL).ne']
  linarith

lemma mark_limit {α : ℕ → ℝ} {L : ℝ} (h : Tendsto α atTop (𝓝 2))
    (hM : 2 ≤ M) (hL : escapeCost D / M < L/2) :
    ∀ᶠ n in atTop, M^(2-α n) ≤ 2 ∧ escapeCost D / (α n-1)*M^(1-α n) ≤ L/2 := by
  have hm : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
  have hp : M ≠ 0 := by linarith
  have h₁ := hm.rpow (h.const_sub 2) (Or.inl hp)
  have h₂ := ((tendsto_const_nhds (x:=escapeCost D)).div (h.sub_const 1)
    (by norm_num)).mul (hm.rpow (h.const_sub 1) (Or.inl hp))
  rw [sub_self,Real.rpow_zero] at h₁
  rw [show (2:ℝ)-1 = 1 by norm_num,show (1:ℝ)-2 = -1 by norm_num,
    div_one, Real.rpow_neg_one,← div_eq_mul_inv] at h₂
  filter_upwards [h₁.eventually_lt_const (one_lt_two), h₂.eventually_lt_const hL] with n hn he
  exact ⟨hn.le,he.le⟩

end NonlinearEW.Sharp.Bias
