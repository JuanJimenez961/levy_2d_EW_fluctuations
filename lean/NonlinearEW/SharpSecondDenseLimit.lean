import NonlinearEW.SharpSecondDense
import NonlinearEW.SharpSecondThinEnergy
import NonlinearEW.SharpSecondThinFourth
import NonlinearEW.SharpUpperRate
import NonlinearEW.BiasVariance

/-!
# A bounded part of the remainder carries a second moment of order g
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
namespace Thin

variable {d r : ℝ}

def factorBound := 4/Real.pi + 1

lemma factorBound_pos : 0 < factorBound := by unfold factorBound; positivity

def tailCost := testCost D 2 * (factorBound * 4)

lemma tailCost_nn : 0 ≤ tailCost D := mul_nonneg (testCost_nn D (by norm_num))
  (mul_nonneg factorBound_pos.le (by norm_num))

def denseScale (d r : ℝ) := radiusScale (tailCost D) (fourthCost D factorBound r)
  (2*(variance D:ℝ)) (signal D d r)

lemma denseScale_pos (d r : ℝ) : 0 < denseScale D d r :=
  zero_lt_one.trans_le (radiusScale_ge ..)

/-- The constant and the amplitude window have no dependence on the upper mark cutoff. -/
theorem dense_fixed (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (hd : 0 < d) (hp : 0 < spotMass D d r)
    (hlog : -1/2 ≤ (2-α)*Real.log (width d))
    (hc : cost α β (mid α) D.t ≤ 1/4)
    (hf : cost α β (mid α) D.t ≤ factorBound * g α (strength α β))
    (hg : g α (strength α β) ≤ 1) (hτ : 2-α ≤ g α (strength α β))
    (hM : 1 ≤ M) (hl : M^(2-α) ≤ 2) (hsM : M*fluctScale α β ≤ 1) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), (denseScale D d r ^ 2)⁻¹ * g α (strength α β) ≤
      ∫ ω, boundedSquare (denseScale D d r ^ 12)
        (Y D N α β a (M*Stein.cutoff α) ω - J D α a (M*Stein.cutoff α) (N ω))
        (J D α a (M*Stein.cutoff α) (N ω)) ∂P := by
  filter_upwards [mark_floor hα h₂] with a h
  obtain ⟨ha,hal,hm⟩ := h
  have hb : level α ≤ M*Stein.cutoff α := (level_le hα h₂).trans
    (le_mul_of_one_le_left (cutoff_pos hα h₂).le hM)
  have hs := (le_mul_of_one_le_left (fluctScale_pos hα h₂ hβ).le hM).trans hsM
  have hmax := Sharp.ceiling_le hα h₂ hβ hsM
  have hG := g_pos h₂ (strength_pos hα hβ)
  have hs' : fluctScale α β ^ 2 ≤ g α (strength α β) :=
    (scale_sq hα h₂ hβ hs).trans (mul_le_of_le_one_right hG.le (by linarith))
  have hu := tail_power_uniform D hN hα h₂ hβ ha (hal.trans hb) hmax hM le_rfl hl hc
  have hA : testCost D 2 * (cost α β (mid α) D.t * 4) ≤
      tailCost D * g α (strength α β) := by
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hf (by norm_num : (0:ℝ) ≤ 4))
      (testCost_nn D (by norm_num))).trans_eq (by unfold tailCost; ring)
  have hv := fourth D hN hα h₂ hβ ha (hal.trans hb) hmax hs hs' factorBound_pos.le hf hd hb r
  obtain ⟨hJ,hH⟩ := Bias.J_second D hN hα h₂ ha (zero_le_one.trans hM) (hal.trans hb) hl
  obtain ⟨hi,hc'⟩ := pairing D hN hα h₂ hβ ha hal hb hm hd hlog hp hs hτ
  have hmid : 3/2 ≤ mid α := by unfold mid; linarith
  exact dense hG hg hmid (mid_right h₂).le (tailCost_nn D) (signal_pos D hp)
    ((Y_meas D α β a _).sub (J_meas D α a _)) (J_meas D α a _)
    (hu.mono hA) hv hJ hH hi hc'



variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))

include hN ha hb hβ h hg

theorem eventual_fixed (hd : 0 < d) (hp : 0 < spotMass D d r) :
    ∀ᶠ n in atTop, 2-α n ≤ g (α n) (strength (α n) (β n)) →
      ∀ M : ℝ, 1 ≤ M → M^(2-α n) ≤ 2 → M * fluctScale (α n) (β n) ≤ 1 →
      ∀ᶠ a in 𝓝[>] (0:ℝ), (denseScale D d r ^ 2)⁻¹ * g (α n) (strength (α n) (β n)) ≤
        ∫ ω, boundedSquare (denseScale D d r ^ 12)
          (Y D (N n) (α n) (β n) a (M*Stein.cutoff (α n)) ω -
            J D (α n) a (M*Stein.cutoff (α n)) (N n ω))
          (J D (α n) a (M*Stein.cutoff (α n)) (N n ω)) ∂P n := by
  have h₁ := cost_limit ha hb hβ h D.ht hg
  rw [mul_zero] at h₁
  have h₂ := factor_limit h D.ht
  rw [factor_two] at h₂
  have h₃ := (h.const_sub 2).mul_const (Real.log (width d))
  rw [sub_self,zero_mul] at h₃
  filter_upwards [h₁.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    h₂.eventually (gt_mem_nhds (lt_add_one (4/Real.pi))),
    h₃.eventually (lt_mem_nhds (show (-1:ℝ)/2 < 0 by norm_num)),
    hg.eventually (gt_mem_nhds zero_lt_one),beta_small ha (strength_limit hb h hg)]
    with n hc hf hlog hx hy
  intro hτ M hM hl hsM
  refine dense_fixed D (hN n) (ha n) (hb n) (hβ n) hd hp hlog.le hc.le ?_
    hx.le hτ hM hl hsM
  rw [cost_eq (hβ n) hy]
  exact mul_le_mul_of_nonneg_right hf.le (g_pos (hb n) (strength_pos (ha n) (hβ n))).le

/-- In the range where the nonlinear contribution can dominate the scalar bias,
a fixed bounded part of the two observables already witnesses its sharp order. -/
theorem dense_second (hh : 0 < ∫ x, D.h x) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
    ∀ᶠ n in atTop, 2-α n ≤ g (α n) (strength (α n) (β n)) →
      ∀ M : ℝ, 1 ≤ M → M^(2-α n) ≤ 2 → M * fluctScale (α n) (β n) ≤ 1 →
      ∀ᶠ a in 𝓝[>] (0:ℝ), c * g (α n) (strength (α n) (β n)) ≤
        ∫ ω, boundedSquare R
          (Y D (N n) (α n) (β n) a (M*Stein.cutoff (α n)) ω -
            J D (α n) a (M*Stein.cutoff (α n)) (N n ω))
          (J D (α n) a (M*Stein.cutoff (α n)) (N n ω)) ∂P n := by
  obtain ⟨d,r,hd,hp⟩ := spot_exists D hh
  have := denseScale_pos D d r
  exact ⟨(denseScale D d r ^ 2)⁻¹,denseScale D d r ^ 12,by positivity,by positivity,
    eventual_fixed D hN ha hb hβ h hg hd hp⟩


end Thin

end NonlinearEW.Sharp
