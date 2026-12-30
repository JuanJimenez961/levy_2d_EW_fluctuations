import NonlinearEW.SharpUpperStein
import NonlinearEW.SharpSecondTransfer

/-!
# Removing the third and higher terms and then both mark truncations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

lemma Power.first {X : Ω → ℝ} (h : Power P p X C) (hp : 1 < p) (hm : Measurable X) :
    (∫ ω, |X ω| ∂P) ≤ C^(1/p) := by
  have hs := zero_lt_one.trans hp
  have hh := lintegral_rpow_le_rpow_lintegral_mul (μ:=P) hm.eNorm zero_lt_one hp
  rw [measure_univ,ENNReal.one_rpow,mul_one] at hh
  simp only [ENNReal.rpow_one] at hh
  have hi := hh.trans (ENNReal.rpow_le_rpow (h.lintegral hs.le) (one_div_pos.mpr hs).le)
  rw [ENNReal.ofReal_rpow_of_nonneg h.nn (one_div_pos.mpr hs).le] at hi
  have he := integral_norm_eq_lintegral_eNorm (μ:=P) hm.aestronglyMeasurable
  exact he.trans_le (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg h.nn _) hi)

lemma Power.square_bound {X : Ω → ℝ} {A : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hC' : C ≤ 1)
    (hm : Measurable X) (h : Power P p X (A * (C * (C * 4)))) :
    (∫ ω, |X ω| ∂P) ≤ (1 + 4*A) * C := by
  have he : A * (C * (C * 4)) ≤ ((1+4*A)*C)^p := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+4*A) hC,
      show A * (C * (C * 4)) = 4*A*C^2 by ring]
    have h₁ : 4*A ≤ (1+4*A)^p := by
      refine (show 4*A ≤ 1+4*A by linarith).trans ?_
      exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ 1+4*A) hp.le)
    rw [← Real.rpow_two]
    exact mul_le_mul h₁ (Real.rpow_le_rpow_of_exponent_ge' hC hC'
      (zero_lt_one.trans hp).le hp₂) (by positivity) (by positivity)
  refine ((h.mono he).first hp hm).trans_eq ?_
  rw [one_div,Real.rpow_rpow_inv (by positivity) (zero_lt_one.trans hp).ne']

def bandError (α β : ℝ) :=
  (1 + 4 * testCost D 1) * cost α β (mid α) D.t + steinError D α β

lemma band_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ Stein.cutoff α) (hmax : Stein.cutoff α ≤ cutHeight β)
    (hc : cost α β (mid α) D.t ≤ 1/4) (hv : 0 < variance D)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (Y D N α β a (Stein.cutoff α) ω) ∂P) -
      ∫ x, f x ∂gaussianReal 0 (variance D)| ≤
      bandError D α β + Stein.factor (variance D) * varCut D α a := by
  have h₁ := approx_bound D hN hα h₂ hβ ha hb hmax hc hv hf
  have h₀ := lip_compare (Y_int D hN hα h₂ hβ ha hb) (approx_int D hN hα h₂ hβ ha hb) hf
  have hp := mid_left h₂
  have hp₂ := mid_right h₂
  have h := cubic_power D hN hα h₂ hβ ha hb hmax le_rfl (by simp) hc
  have h' := Power.square_bound (hα.trans hp) hp₂.le (testCost_nn D zero_le_one)
    (cost_nn hα hβ.le hp hp₂ D.ht.le) (hc.trans (by norm_num))
    (((Y_meas D _ _ _ _).sub (J_meas D _ _ _)).sub (R_meas D _ _ _ _)) h
  simp only [approx,← sub_sub] at h₀
  rw [bandError,add_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add (h₀.trans h') h₁)

def totalError (α β : ℝ) := escape D α β (Stein.cutoff α) + bandError D α β

theorem full_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (hmax : Stein.cutoff α ≤ cutHeight β)
    (hc : cost α β (mid α) D.t ≤ 1/4) (hv : 0 < variance D)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (D.fluctuation N α β ω) ∂P) -
      ∫ x, f x ∂gaussianReal 0 (variance D)| ≤ totalError D α β := by
  have hs := ((fullCut_limit D hN hα h₂ hβ hf).sub_const
    (∫ x, f x ∂gaussianReal 0 (variance D))).abs
  have hi : Tendsto invLevel atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  have hl := ((varCut_zero D h₂).comp hi).const_mul (Stein.factor (variance D))
  have ht := (hl.const_add (bandError D α β)).const_add (escape D α β (Stein.cutoff α))
  rw [mul_zero,add_zero] at ht
  refine le_of_tendsto_of_tendsto hs ht ?_
  filter_upwards [tendsto_invLevel.eventually (gt_mem_nhds (cutoff_pos hα h₂))] with k hk
  have h₁ := (lip_compare (fullCut_int D hN hα hβ.le k)
    (Y_int D hN hα h₂ hβ (invLevel_pos k) hk.le) hf).trans (fullCut_error D hN hα h₂ hβ hk.le)
  have h₂' := band_bound D hN hα h₂ hβ (invLevel_pos k) hk.le hmax hc hv hf
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂')

end NonlinearEW.Sharp
