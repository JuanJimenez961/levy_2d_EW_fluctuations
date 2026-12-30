import NonlinearEW.PositiveMeshFourth

/-!
# The variance and discarded-energy rates, with uniform constants
-/
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive
variable {κ M τ t G ρ b R z q K H U A D E c₀ : ℝ} {m J : ℕ}


namespace Mesh
variable (x : Mesh q A D E)

def radiusCost (x : Mesh q A D E) (G ρ M t K : ℝ) :=
  |4*π*freeCorrection G ρ t M| + K * (1+2*x.Q)

def stripCost (x : Mesh q A D E) (G ρ : ℝ) :=
  3*(x.c+1) * ceilingCoeff G ρ

def precision (x : Mesh q A D E) (G ρ M t K : ℝ) :=
  t * x.radiusCost G ρ M t K + x.stripCost G ρ + 4 * t * ceilingCoeff G ρ * (x.c+1)

theorem radiusCost_nn (hK : 0 ≤ K) (G ρ M t : ℝ) : 0 ≤ x.radiusCost G ρ M t K := by
  have := x.Q_pos
  unfold radiusCost
  positivity

theorem precision_nn (hK : 0 ≤ K) (ht : 0 ≤ t) (G ρ M : ℝ) :
    0 ≤ x.precision G ρ M t K := by
  have := x.radiusCost_nn hK G ρ M t
  have := ceilingCoeff_pos G ρ
  have := x.c_pos
  unfold precision stripCost
  positivity

theorem difference_bound (w : Region κ M τ t G ρ) (s : Tail (buffer G ρ) q K)
    (hs : 1 ≤ ell τ) :
    unrestrictedCoeff κ M τ t - coefficient (x.orders τ) κ M τ (x.margin τ) ≤
      x.radiusCost G ρ M t K * smallScale τ := by
  have h₁ := w.unrestricted_upper
  have h₂ := w.coeff_lower s (x.margin_pos w.pos hs).le (x.orders τ)
  have h₃ := mul_le_mul_of_nonneg_left ((x.tail_bound w.pos).trans (smallScale_ge w.pos.le hs))
    s.constant.le
  have h₄ := mul_le_mul_of_nonneg_left (smallScale_ge w.pos.le hs)
    (abs_nonneg (4*π*freeCorrection G ρ t M))
  unfold radiusCost
  unfold margin at h₂ ⊢
  linarith

theorem coeff_abs (w : Region κ M τ t G ρ) (s : Tail (buffer G ρ) q K)
    (hs : 1 ≤ ell τ) :
    |coefficient (x.orders τ) κ M τ (x.margin τ) - variance κ| ≤
      x.radiusCost G ρ M t K * smallScale τ := by
  have h₁ := (w.coeff_upper (x.margin_pos w.pos hs).le (x.orders τ)).trans
    w.unrestricted_upper
  have h₂ := w.coeff_lower s (x.margin_pos w.pos hs).le (x.orders τ)
  have h₃ := mul_le_mul_of_nonneg_left ((x.tail_bound w.pos).trans (smallScale_ge w.pos.le hs))
    s.constant.le
  have h₄ := mul_le_mul_of_nonneg_left (smallScale_ge w.pos.le hs)
    (abs_nonneg (4*π*freeCorrection G ρ t M))
  have hK := s.constant
  have hQ := x.Q_pos
  have ha := smallScale_pos w.pos hs
  have h₅ : 0 ≤ K * (1+2*x.Q) * smallScale τ := by positivity
  have h₆ := mul_nonneg (abs_nonneg (4*π*freeCorrection G ρ t M)) ha.le
  unfold radiusCost
  unfold margin at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

theorem strip_bound (w : Region κ M τ t G ρ) (hs : 1 ≤ ell τ) :
    strips (x.orders τ) (x.cells τ) τ (x.margin τ) *
        coefficient (x.orders τ) κ M τ (x.margin τ) ≤ x.stripCost G ρ * smallScale τ := by
  have hc := (w.coeff_upper (x.margin_pos w.pos hs).le (x.orders τ)).trans
    w.unrestricted_ceiling
  have hp := smallScale_pos w.pos hs
  have h := x.c_pos
  refine (mul_le_mul (x.strips_bound w.pos hs) hc (w.total_nn _ _) (by positivity)).trans_eq ?_
  unfold stripCost
  ring

theorem loss_bound (w : Region κ M τ t G ρ) (s : Tail (buffer G ρ) q K)
    (hs : 1 ≤ ell τ) :
    loss (x.orders τ) (x.cells τ) κ M τ t (x.margin τ) ≤
      x.precision G ρ M t K * smallScale τ := by
  have h₁ := mul_le_mul_of_nonneg_left (x.difference_bound w s hs) w.horizon.le
  have h₂ := x.strip_bound w hs
  have h₃ := mul_le_mul w.unrestricted_ceiling (x.mask_bound w.pos hs)
    (maskLoss_nn ..) (ceilingCoeff_pos _ _).le
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) w.horizon.le)
  unfold precision loss
  linarith

theorem variance_abs (w : Region κ M τ t G ρ) (s : Tail (buffer G ρ) q K)
    (hs : 1 ≤ ell τ) {a v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ U * t) (hU : 0 ≤ U)
    (hv : (a - U * strips (x.orders τ) (x.cells τ) τ (x.margin τ)) *
      coefficient (x.orders τ) κ M τ (x.margin τ) ≤ v)
    (hv' : v ≤ a * coefficient (x.orders τ) κ M τ (x.margin τ)) :
    |v - variance κ * a| ≤ x.precision G ρ M t K * smallScale τ * U := by
  have hu := x.radiusCost_nn s.constant.le G ρ M t
  have hp := smallScale_pos w.pos hs
  have ht := w.horizon
  have hc := x.c_pos
  have hz := ceilingCoeff_pos G ρ
  have h₁ := (mul_le_mul_of_nonneg_left (x.coeff_abs w s hs) ha).trans
    (mul_le_mul_of_nonneg_right ha' (mul_nonneg hu hp.le))
  rw [← abs_of_nonneg ha,← abs_mul,abs_le] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (x.strip_bound w hs) hU
  have h₃ : 0 ≤ 4 * t * ceilingCoeff G ρ * (x.c+1) * smallScale τ * U := by positivity
  have h₄ : 0 ≤ x.stripCost G ρ * smallScale τ * U := by unfold stripCost; positivity
  rw [abs_le,precision]
  constructor <;> linarith

theorem mask_small_eventually :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), maskLoss (x.orders τ) τ (x.margin τ) ≤ 1/2 := by
  have h := smallScale_tendsto.const_mul (x.c+1)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    self_mem_nhdsWithin,ell_one_eventually] with τ he ht hl
  exact (x.mask_bound ht hl).trans (le_of_lt he)

end Mesh
end NonlinearEW.Positive
