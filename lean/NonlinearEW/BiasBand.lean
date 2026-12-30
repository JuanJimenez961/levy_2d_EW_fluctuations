import NonlinearEW.BiasAbsorb

/-! A lower estimate on the finite band, with constants independent of its upper endpoint. -/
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

def witness (c u : ℝ) := u * gain D c / 2 / lipConst

include hv hu in
lemma witness_pos (hc : 0 < c) : 0 < witness D c u :=
  div_pos (half_pos (mul_pos hu (gain_pos D hv hc))) lip_pos

include hv hu in
lemma absorb {s t η X Z A B : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hx : 0 ≤ s)
    (hη : η ≤ t+s) (he : u*loss D ≤ gain D c/2)
    (hB : 0 ≤ B) (hd : t ≤ s → c*s ≤ B)
    (h₁ : u*drift D*t - u^2*(thirdCost D*t) ≤ Z)
    (h₂ : |A| ≤ 12*u^2*tangentCost D 2*η)
    (h₃ : u/8*B ≤ X-Z-A) : witness D c u * (t+s) ≤ X / lipConst := by
  have hgain := mul_le_mul_of_nonneg_left (gain_le D hv hc ht hB hd) hu.le
  have hloss := mul_le_mul_of_nonneg_left he (mul_nonneg hu.le (add_nonneg ht hx))
  have h₄ := mul_le_mul_of_nonneg_left hη
    (mul_nonneg (show 0 ≤ 12*u^2 by positivity) (tangentCost_nn D (by norm_num : (0:ℝ) ≤ 2)))
  have h₅ := mul_nonneg (sq_nonneg u) (mul_nonneg (thirdCost_nn D) hx)
  unfold loss at hloss
  rw [witness,div_mul_eq_mul_div,div_le_div_iff_of_pos_right lip_pos]
  linarith only [hgain,hloss,h₁,(abs_le.mp h₂).1,h₃,h₄,h₅]

def onBand (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β a M R : ℝ) :=
  ∫ ω, Thin.boundedSquare R
    (Y D N α β a (M*Stein.cutoff α) ω-J D α a (M*Stein.cutoff α) (N ω))
    (J D α a (M*Stein.cutoff α) (N ω)) ∂P

include hN hα h₂ hβ hM hl hu hs hr hv in
lemma band_lower (hc : 0 < c) (he : u*loss D ≤ gain D c/2)
    (hf : fluctScale α β ≤ 1)
    (hd : 2-α ≤ g α (strength α β) → ∀ᶠ a in 𝓝[>] 0,
      c*g α (strength α β) ≤ onBand D N P α β a M R) :
    ∀ᶠ a in 𝓝[>] 0, witness D c u * (2-α+g α (strength α β)) ≤
      ∫ ω, normalized (variance D) u (Y D N α β a (M*Stein.cutoff α) ω) ∂P := by
  have hd' : ∀ᶠ a in 𝓝[>] 0, 2-α ≤ g α (strength α β) →
      c*g α (strength α β) ≤ onBand D N P α β a M R := by
    by_cases hx : 2-α ≤ g α (strength α β)
    · exact (hd hx).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hx h).elim
  have hcut : 0 < 2*Stein.cutoff α := mul_pos (by norm_num) (cutoff_pos hα h₂)
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (gt_mem_nhds hcut)),
    extra_variance D hα h₂ hv, hd'] with a ha hb hx hq
  have hb' : a ≤ M*Stein.cutoff α :=
    hb.le.trans (mul_le_mul_of_nonneg_right hM (cutoff_pos hα h₂).le)
  have h₁ := linear_lower D hN hα h₂ ha hM hl hb.le hu hs hv hx
  have h₂' := tangent_uniform D hN hα h₂ hβ ha hb' (by linarith : 1 ≤ M) le_rfl hl
    (dH_meas (variance D) u) (dH_bound (variance D).coe_nonneg hs)
    (by positivity : 0 ≤ 12*u^2) (mixed_bound (variance D).coe_nonneg hs)
  have h₃ := expected_remainder hu (variance D).coe_nonneg hs hr
    (Y_int D hN hα h₂ hβ ha hb') (J_int D hN hα h₂ ha hb')
  unfold normalized
  rw [integral_div]
  exact absorb D hu hv hc (sub_nonneg.mpr h₂.le)
    (g_pos h₂ (strength_pos hα hβ)).le (scale_rate hα h₂ hβ hf) he
    (integral_nonneg fun _ => Thin.boundedSquare_nn _ _ _) hq h₁ h₂' h₃

end NonlinearEW.Sharp.Bias
