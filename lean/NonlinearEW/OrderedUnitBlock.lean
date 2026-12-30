import NonlinearEW.OrderedPlan

/-!
# Rescaled variance and normal approximation on each retained interval

The test at the terminal vertex is cut off on a strip of width τ.
We keep its area error explicitly and apply the normal approximation
with a common mesh and cap in local units.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (A C U critical radius variance density ell smallScale minimumCap
  subcritical Schedule Mesh Ready Region)
variable {G D c t s b τ α β κ M : ℝ} {i j m J : ℕ}
open NonlinearEW.Positive (area costFactor)
open NonlinearEW.Positive.Normal (v v_nn Centered normalConstant normalConstant_pos)
open IndependentArray (logLaw)
variable {p : Plan G D c}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]

namespace Plan
variable (p : Plan G D c)

def normalCost := normalConstant * costFactor G p.schedule.slack 1 (endBound 1) (sliceBound 1) c

def precision := p.mesh.precision G p.schedule.slack (minimumCap 1 G) 1 p.schedule.K

def varianceCost := (p.precision + variance G) * sliceBound 1

def bar := p.varianceCost + slope G

def blockCost (κ τ : ℝ) := √(κ*τ) * (p.normalCost * τ^2)

theorem normalCost_pos : 0 < p.normalCost := mul_pos normalConstant_pos (Positive.costFactor_pos ..)

lemma variance_nn : 0 ≤ p.varianceCost := by
  have hp : 0 ≤ p.precision :=
    p.mesh.precision_nn p.schedule.tail.constant.le zero_le_one G _ _
  have hv := Positive.variance_pos (show G ∈ Ico 0 critical from ⟨p.range.1.le,p.range.2⟩)
  exact mul_nonneg (add_nonneg hp hv.le) (end_control 1 0).energy

lemma bar_pos : 0 < p.bar := add_pos_of_nonneg_of_pos p.variance_nn (slope_pos p.range)

lemma blockCost_nn (κ τ : ℝ) : 0 ≤ p.blockCost κ τ :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg p.normalCost_pos.le (sq_nonneg _))

end Plan

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))

def Z : ℕ → Ω → ℝ := r.strip.row hN (p.mesh.orders (2-α)) (p.mesh.cells (2-α))

theorem centered (j : ℕ) : Centered P (r.Z hN j) := r.strip.row_centered hN _ _ j

theorem independent : iIndepFun (r.Z hN) P := r.strip.independent hN _ _

def normalized (hj : j < length (2-α)) : Ω → ℝ :=
  Positive.tunedSum ((zoom r.alpha_pos (scaleAt_pos zero_lt_one 0 j) 1).mecke hN)
    (r.local_ready hj).setup (early_control r.pos.le) (r.local_ready hj).tuned

theorem Z_eq (hj : j < length (2-α)) :
    r.Z hN j = fun ω => √(attenuate κ (2-α) j * (2-α)) * r.normalized hN hj ω := by
  rw [Z,Strip.row,Strip.group_scaled,← attenuate_local]
  rfl

theorem normalized_law (hj : j < length (2-α)) :
    BlockLaw P (r.normalized hN hj) (p.normalCost * (2-α)^2) := by
  intro f hf
  have hz := Positive.tuned_normal
    ((zoom r.alpha_pos (scaleAt_pos zero_lt_one 0 j) 1).mecke hN)
    (r.local_ready hj).setup (early_control r.pos.le) (r.local_ready hj).tuned hf
  rw [Real.rpow_two] at hz
  exact hz

theorem block_law (j : ℕ) (hj : j < length (2-α)) :
    BlockLaw P (r.Z hN j) (p.blockCost κ (2-α)) := by
  rw [r.Z_eq hN hj]
  have hp := mul_pos (attenuate_pos r.strength (2-α) j) r.pos
  exact LipCost.mono ((r.normalized_law hN hj).scale (Real.sqrt_pos_of_pos hp))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (attenuate_le r.strength.le r.pos.le _) r.pos.le))
      (mul_nonneg p.normalCost_pos.le (sq_nonneg _)))

theorem normalized_variance (hj : j < length (2-α)) :
    |v P (r.normalized hN hj) - variance (attenuate κ (2-α) j) * area (earlyEnd (2-α)) 0 1| ≤
      p.precision * smallScale (2-α) * sliceBound 1 := by
  have h := Positive.tuned_variance
    ((zoom r.alpha_pos (scaleAt_pos zero_lt_one 0 j) 1).mecke hN)
    (r.local_ready hj).setup (early_control r.pos.le) (r.local_ready hj).tuned
  rw [Schedule.cap_eq (r.local_ready hj).setup.beta] at h
  rw [← attenuate_local]
  exact h

theorem normalized_error (hj : j < length (2-α)) :
    |v P (r.normalized hN hj) - slope (attenuate κ (2-α) j)| ≤
      p.varianceCost * smallScale (2-α) := by
  have ha := early_area r.pos.le r.small.short
  have hx := attenuate_inside r.inside r.pos.le j
  have hx' : attenuate κ (2-α) j ∈ Ico 0 critical := ⟨hx.1.le,hx.2⟩
  have hg := Positive.strictMonoOn_variance.monotoneOn hx' ⟨p.range.1.le,p.range.2⟩
    ((attenuate_le r.strength.le r.pos.le j).trans r.upper)
  have hu := (early_control r.pos.le).energy
  have he := mul_le_mul hg
    (ha.trans (mul_le_mul_of_nonneg_left r.step hu)) (abs_nonneg _)
    ((Positive.variance_pos hx').le.trans hg)
  rw [← abs_of_pos (Positive.variance_pos hx'),← abs_mul,mul_sub,
    mul_one_div,← slope] at he
  refine (abs_sub_le _ _ _).trans ((add_le_add (r.normalized_variance hN hj) he).trans_eq ?_)
  unfold Plan.varianceCost
  ring

theorem variance_error (j : ℕ) (hj : j < length (2-α)) :
    |v P (r.Z hN j) - speed (attenuate κ (2-α) j)*(2-α)| ≤
      p.varianceCost * smallScale (2-α) * (attenuate κ (2-α) j * (2-α)) := by
  have hp := mul_pos (attenuate_pos r.strength (2-α) j) r.pos
  rw [r.Z_eq hN hj,Positive.Normal.v_scale,Real.sq_sqrt hp.le,speed_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (r.normalized_error hN hj) hp.le)
  conv_rhs => rw [← abs_of_pos hp,← abs_mul]
  apply le_of_eq
  congr 1
  ring

theorem variance_bound (j : ℕ) (hj : j < length (2-α)) :
    v P (r.Z hN j) ≤ p.bar * (attenuate κ (2-α) j * (2-α)) := by
  have hp := attenuate_pos r.strength (2-α) j
  have hs := speed_le p.range hp ((attenuate_le r.strength.le r.pos.le j).trans r.upper)
  have he := ((le_abs_self _).trans (r.variance_error hN j hj)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.variance_nn r.small.step)
      (mul_pos hp r.pos).le)
  unfold Plan.bar
  linarith [mul_le_mul_of_nonneg_right hs r.pos.le]

end Run
end Rate
end NonlinearEW.Ordered
