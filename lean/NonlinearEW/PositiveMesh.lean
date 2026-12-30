import NonlinearEW.PositiveCoeff

/-!
# Choosing the orders, grid, and margin

We write the scales as exponentials of the logarithmic distance to
the endpoint. The number of time cells is a positive integer.
-/
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive
variable {κ M τ t G ρ b R z q K H U A D E c₀ : ℝ} {m J : ℕ}


def ell (τ : ℝ) := -Real.log τ
def smallScale (τ : ℝ) := τ * ell τ

theorem smallScale_tendsto : Tendsto smallScale (𝓝[>] 0) (𝓝 0) := by
  unfold smallScale
  simpa [ell,mul_comm] using
    (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg

theorem ell_one (hτ : 0 < τ) (hs : τ ≤ exp (-1)) : 1 ≤ ell τ := by
  have h := Real.log_le_log hτ hs
  rw [Real.log_exp] at h
  unfold ell
  linarith

theorem ell_one_eventually : ∀ᶠ τ in 𝓝[>] (0:ℝ), 1 ≤ ell τ := by
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (-1))] with τ hτ
  exact ell_one hτ.1 hτ.2.le

theorem smallScale_ge (hτ : 0 ≤ τ) (hs : 1 ≤ ell τ) : τ ≤ smallScale τ :=
  le_mul_of_one_le_right hτ hs

theorem smallScale_pos (hτ : 0 < τ) (hs : 1 ≤ ell τ) : 0 < smallScale τ :=
  hτ.trans_le (smallScale_ge hτ.le hs)

theorem exp_neg_ell (hτ : 0 < τ) : exp (-ell τ) = τ := by
  rw [ell,neg_neg,exp_log hτ]

structure Mesh (q A D E : ℝ) where
  rate : q ∈ Ioo 0 1
  base : 1 ≤ A
  d : 0 ≤ D
  e : 0 < E

namespace Mesh
variable (x : Mesh q A D E)

def c (_x : Mesh q A D E) := (-log q)⁻¹
def P (x : Mesh q A D E) := (x.c+1)*log 1920 + 4*E
def Q (x : Mesh q A D E) := x.P + 8 + D + (x.c+1)*log A

def orders (x : Mesh q A D E) (τ : ℝ) := ⌈x.c * ell τ⌉₊
def cells (x : Mesh q A D E) (τ : ℝ) := ⌈exp (x.P * ell τ)⌉₊ + 1
def margin (x : Mesh q A D E) (τ : ℝ) := x.Q * smallScale τ

instance (τ : ℝ) : NeZero (x.cells τ) := ⟨Nat.succ_ne_zero _⟩

theorem c_pos : 0 < x.c := inv_pos.mpr (neg_pos.mpr (Real.log_neg x.rate.1 x.rate.2))

theorem P_pos : 0 < x.P := by
  have hc := x.c_pos
  have he := x.e
  have hl := Real.log_pos (show (1:ℝ) < 1920 by norm_num)
  unfold P
  positivity

theorem Q_ge : x.P + 8 ≤ x.Q := by
  have hc := x.c_pos
  have hd := x.d
  have hl := Real.log_nonneg x.base
  unfold Q
  exact (le_add_of_nonneg_right hd).trans (le_add_of_nonneg_right (by positivity))

theorem Q_pos : 0 < x.Q := (add_pos x.P_pos (by norm_num)).trans_le x.Q_ge

theorem orders_le (hs : 1 ≤ ell τ) : (x.orders τ : ℝ) ≤ (x.c+1) * ell τ := by
  have hℓ := zero_lt_one.trans_le hs
  have hc := x.c_pos
  exact (Nat.ceil_lt_add_one (show 0 ≤ x.c * ell τ by positivity)).le.trans (by linarith)

theorem cells_le (hs : 1 ≤ ell τ) : (x.cells τ : ℝ) ≤ 3 * exp (x.P * ell τ) := by
  have hl := one_le_exp_iff.mpr (mul_nonneg x.P_pos.le (zero_le_one.trans hs))
  unfold cells
  push_cast
  linarith [Nat.ceil_lt_add_one (exp_pos (x.P * ell τ)).le]

theorem cells_ge (τ : ℝ) : exp (x.P * ell τ) ≤ (x.cells τ : ℝ) := by
  unfold cells
  push_cast
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem margin_pos (hτ : 0 < τ) (hs : 1 ≤ ell τ) : 0 < x.margin τ :=
  mul_pos x.Q_pos (smallScale_pos hτ hs)

theorem margin_div (hτ : 0 < τ) : x.margin τ / τ = x.Q * ell τ := by
  unfold margin smallScale
  field_simp

theorem exp_gap (hτ : 0 < τ) : fromLog τ 1 (x.margin τ) = exp (-(x.Q * ell τ)) := by
  rw [fromLog,one_mul,x.margin_div hτ]

theorem tail_bound (hτ : 0 < τ) : q ^ x.orders τ ≤ τ := by
  have hq := Real.log_neg x.rate.1 x.rate.2
  have hl : x.c * ell τ * log q = -ell τ := by
    have hn := hq.ne
    unfold c
    field_simp
  calc
    _ = exp ((x.orders τ:ℝ) * log q) := by rw [Real.exp_nat_mul,Real.exp_log x.rate.1]
    _ ≤ exp (x.c * ell τ * log q) := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (Nat.le_ceil _) hq.le)
    _ = _ := by rw [hl,exp_neg_ell hτ]

theorem mask_bound (hτ : 0 < τ) (hs : 1 ≤ ell τ) :
    maskLoss (x.orders τ) τ (x.margin τ) ≤ (x.c+1)*smallScale τ := by
  have hl := zero_lt_one.trans_le hs
  have hq : 2 ≤ x.Q := by linarith [x.P_pos,x.Q_ge]
  have he : ell τ ≤ exp (x.margin τ / (2*τ)) := by
    rw [mul_comm (2:ℝ),← div_div, x.margin_div hτ]
    exact (show ell τ ≤ x.Q * ell τ / 2 by nlinarith).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have ha : exp (-exp (x.margin τ / (2*τ))) ≤ τ :=
    (exp_le_exp.mpr (neg_le_neg he)).trans_eq (exp_neg_ell hτ)
  refine (mul_le_mul (x.orders_le hs) ha (exp_pos _).le ?_).trans_eq ?_
  · have := x.c_pos
    positivity
  · unfold smallScale
    ring

theorem strips_bound (hτ : 0 < τ) (hs : 1 ≤ ell τ) :
    strips (x.orders τ) (x.cells τ) τ (x.margin τ) ≤ 3*(x.c+1)*smallScale τ := by
  have hl := zero_lt_one.trans_le hs
  have hc := x.c_pos
  rw [strips,x.exp_gap hτ]
  refine (mul_le_mul (x.cells_le hs) (mul_le_mul_of_nonneg_right (x.orders_le hs)
    (exp_pos _).le) (by positivity) (by positivity)).trans ?_
  calc
    _ = 3*(x.c+1) * (exp (x.P * ell τ + -(x.Q * ell τ)) * ell τ) := by rw [exp_add]; ring
    _ ≤ _ := by
      unfold smallScale
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hl.le) (by positivity)
      refine (exp_le_exp.mpr ?_).trans_eq (exp_neg_ell hτ)
      nlinarith [mul_le_mul_of_nonneg_right x.Q_ge hl.le]

end Mesh
end NonlinearEW.Positive
