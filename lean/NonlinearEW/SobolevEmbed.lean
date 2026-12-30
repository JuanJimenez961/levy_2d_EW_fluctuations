import NonlinearEW.SobolevDyadicBound

/-!
# Dual Sobolev embedding for integrable planar densities

For every 1 < e < 2 and r > 2/e - 1, an L¹ ∩ Lᵉ density determines
a unique element of H^{-r}(ℝ²), with norm bounded by a constant times
its Lᵉ norm. This is the full range needed for compact localization.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {e r : ℝ} {f : E → ℂ}

lemma Represents.lintegral_sq {v : H^{-r}(E)} (h : Represents f v) :
    (∫⁻ z, ENNReal.ofReal (‖weighted r f z‖^2)) = ENNReal.ofReal (‖v‖^2) := by
  have h₂ := h.weighted_L2
  rw [h.norm_sq,ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂)
      (ae_of_all _ (fun z => sq_nonneg _))]

lemma weighted_fatou {g : ℕ → E → ℂ} {X : ℕ → H^{-r}(E)}
    (hg : ∀ k, Represents (g k) (X k))
    (ht : ∀ z, Tendsto (fun k => 𝓕 (g k) z) atTop (𝓝 (𝓕 f z))) :
    (∫⁻ z, ENNReal.ofReal (‖weighted r f z‖^2)) ≤
      liminf (fun k => ENNReal.ofReal (‖X k‖^2)) atTop := by
  have hm (k) := ((continuous_weighted (hg k).int r).measurable.norm.pow_const
    (2:ℕ)).ennreal_ofReal
  have he (z : E) : Tendsto (fun k => ENNReal.ofReal (‖weighted r (g k) z‖^2)) atTop
      (𝓝 (ENNReal.ofReal (‖weighted r f z‖^2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.smul (ht z)).norm.pow 2)
  have h := lintegral_liminf_le (μ:=volume) (u:=atTop) hm
  simp_rw [fun z => (he z).liminf_eq,fun k => (hg k).lintegral_sq] at h
  exact h

lemma represents_bounded {C : ℝ} (hC : 0 ≤ C) (hf : Integrable f)
    (hb : (∫⁻ z, ENNReal.ofReal (‖weighted r f z‖^2)) ≤ ENNReal.ofReal (C^2)) :
    ∃ v : H^{-r}(E), Represents f v ∧ ‖v‖ ≤ C := by
  have hm := (continuous_weighted hf r).aestronglyMeasurable (μ:=volume)
  have h₂ : MemLp (weighted r f) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ⟨hm.norm.pow 2,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have h := represents_of_weighted hf h₂
  refine ⟨_,h,le_of_sq_le_sq ?_ hC⟩
  rw [h.lintegral_sq] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hb

open NonlinearEW.Sobolev.Dyadic

lemma normalized_embedding (hd : Module.finrank ℝ E = 2)
    (he : 1 < e) (he₂ : e < 2) (hr : 2/e - 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℂ, Integrable f → Integrable (fun x => ‖f x‖^e) →
      mass e f ≤ 1 → ∃ v : H^{-r}(E), Represents f v ∧ ‖v‖ ≤ C := by
  obtain ⟨q,hq,hrq,hx⟩ := split_exists he hr
  have hd' : (Module.finrank ℝ E : ℝ) < 2*q := by rw [hd]; push_cast; linarith
  have hρ := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
    (by linarith : Dyadic.exponent e r q / 2 < 0)
  let C := 1 + Real.sqrt (weightMass E q + 2) * (1 - (2:ℝ)^(Dyadic.exponent e r q / 2))⁻¹
  have hC : 0 ≤ C := by unfold C; positivity [sub_pos.mpr hρ]
  have hr₀ : 0 ≤ r := by
    have h : 1 < 2/e := (lt_div_iff₀ (zero_lt_one.trans he)).mpr (by linarith)
    linarith
  refine ⟨C,hC,fun f hf hi ha => represents_bounded hC hf ?_⟩
  have hrep (k) := regular_rep hr₀ (trunc_int hf k) (trunc_L2 hf k)
  apply (weighted_fatou hrep (trunc_fft hf)).trans
  rw [← liminf_const (f:=atTop (α:=ℕ)) (ENNReal.ofReal (C^2))]
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (uniform_bound he he₂ hr₀ hq hrq hd' hx hf hi ha k) 2)
/-- Planar dual Sobolev embedding with the full strict exponent range. -/
theorem embedding (hd : Module.finrank ℝ E = 2)
    (he : 1 < e) (he₂ : e < 2) (hr : 2/e - 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℂ, Integrable f → Integrable (fun x => ‖f x‖^e) →
      ∃ v : H^{-r}(E), Represents f v ∧ ‖v‖ ≤ C * (∫ x, ‖f x‖^e)^(1/e) := by
  obtain ⟨C,hC,h⟩ := normalized_embedding hd he he₂ hr
  refine ⟨C,hC,fun f hf hi => ?_⟩
  have he₀ := zero_lt_one.trans he
  rcases (mass_nn e f).eq_or_lt with h₀|h₀
  · have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) hi).mp h₀.symm
    have hf₀ : (fun _ => (0:ℂ)) =ᵐ[volume] f := by
      filter_upwards [hz] with x hx
      by_contra h'
      have hh := Real.rpow_pos_of_pos (norm_pos_iff.mpr (Ne.symm h')) e
      exact hh.ne' hx
    refine ⟨0,(Represents.zero (-r)).congr hf₀,?_⟩
    rw [norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (mass_nn _ _) _)
  let a := (mass e f)^(1/e)
  have ha : 0 < a := Real.rpow_pos_of_pos h₀ _
  have ha' : a^e = mass e f := by
    unfold a
    rw [← Real.rpow_mul h₀.le,
      one_div_mul_cancel he₀.ne',Real.rpow_one]
  have heq (x) : ‖(a⁻¹ • f) x‖ ^ e = (mass e f)⁻¹ * ‖f x‖^e := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      Real.mul_rpow (inv_pos.mpr ha).le (norm_nonneg _),Real.inv_rpow ha.le,ha']
  have hi' : Integrable (fun x => ‖(a⁻¹ • f) x‖^e) := by
    simp_rw [heq]
    exact hi.const_mul _
  have hm : mass e (a⁻¹ • f) ≤ 1 := by
    unfold Dyadic.mass
    simp_rw [heq]
    rw [integral_const_mul]
    exact (inv_mul_cancel₀ h₀.ne').le
  obtain ⟨v,hv,hv'⟩ := h _ (hf.smul a⁻¹) hi' hm
  refine ⟨a • v,(hv.smul a).congr ?_,?_⟩
  · rw [smul_inv_smul₀ ha.ne']
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_comm]
    exact mul_le_mul_of_nonneg_right hv' ha.le

end NonlinearEW.Sobolev
