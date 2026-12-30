import NonlinearEW.PositiveAccuracy

/-!
# Restricted and unrestricted normal approximations

The bounds hold for a common signed endpoint with a uniform
space-time bound and a uniform slice energy. They allow a different
endpoint at every noise strength.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ q K A D E c₀ : ℝ} {x : Mesh q A D E}


theorem sqrt_comparison {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : |a-b| ≤ e^2) : |Real.sqrt a - Real.sqrt b| ≤ e := by
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have he' := abs_le.mp h
  rw [abs_le]
  constructor
  · nlinarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
  · nlinarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]

def tunedSum (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α)) : Ω → ℝ :=
  restricted hN h g y.region.horizon.le (x.orders (2-α)) (x.cells (2-α))

def scaled (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (g : Control t B H U)
    (w : Region κ (β*L) (2-α) t G ρ) (ω : Ω) :=
  (√(κ*(2-α)))⁻¹ * unrestricted hN h g w ω

theorem scaled_L2 (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (g : Control t B H U)
    (w : Region κ (β*L) (2-α) t G ρ) :
    MemLp (scaled hN h g w) 2 P := by
  unfold scaled
  exact (Lp.memLp (unrestricted hN h g w)).const_mul _

theorem scaled_int (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (g : Control t B H U)
    (w : Region κ (β*L) (2-α) t G ρ) :
    Integrable (scaled hN h g w) P := (scaled_L2 hN h g w).integrable (by norm_num)

theorem tuned_centered (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α)) :
    Centered P (tunedSum hN h g y) :=
  restricted_centered hN h g _ _ _

theorem tuned_variance (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α)) :
    |Normal.v P (tunedSum hN h g y) - variance κ * area B 0 t| ≤
      x.precision G ρ (β*L) t K * smallScale (2-α) * U := by
  have hs := y.region.horizon.le
  have hv := restricted_variance hN h g hs (x.orders (2-α)) (x.cells (2-α))
  exact x.variance_abs y.region y.tail y.log (area_nn ..)
    (by simpa using g.area_le (show Slab t 0 t from ⟨le_rfl,hs,le_rfl⟩))
    g.energy hv.1 hv.2

theorem tuned_residual (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α)) :
    Normal.v P (fun ω => scaled hN h g y.region ω - tunedSum hN h g y ω) ≤
      x.precision G ρ (β*L) t K * smallScale (2-α) * U :=
  (restricted_error hN h g y.region y.mask (x.cells (2-α))).trans (y.loss g.energy)

theorem tuned_fourth (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α)) :
    Normal.q P (tunedSum hN h g y) ≤ 3*(t*U*ceilingCoeff G ρ)^2 +
      costFactor G ρ t H U c₀ ^ 4 := by
  have hw := y.region.horizon
  have hv := (restricted_upper hN h g hw.le (x.orders (2-α)) (x.cells (2-α))).trans
    (mul_le_mul_of_nonneg_left y.upper (mul_nonneg hw.le g.energy))
  exact (restricted_fourth hN h g _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v_nn ..) hv _) (by norm_num))
    (y.fourthCost_uniform g.energy _))

theorem tuned_normal (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α))
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (tunedSum hN h g y ω) ∂P) -
        target (Real.sqrt (Normal.v P (tunedSum hN h g y))) f| ≤
      normalConstant * costFactor G ρ t H U c₀ * (2-α)^E := by
  rw [mul_assoc]
  exact restricted_normal hN h g _ _ _
    (mul_pos (costFactor_pos ..) (Real.rpow_pos_of_pos h.tau _)) (y.fourthCost g.energy _) hf

theorem integrable_abs_from_v {X : Ω → ℝ} (hX : MemLp X 2 P) {ε : ℝ}
    (hε : 0 < ε) (hv : Normal.v P X ≤ ε^2) : (∫ ω, |X ω| ∂P) ≤ ε :=
  integral_abs_le (hX.integrable (by norm_num)) hX.integrable_sq hε hv

theorem tuned_lip (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α))
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (scaled hN h g y.region ω) ∂P) - (∫ ω, f (tunedSum hN h g y ω) ∂P)| ≤
      x.dev G ρ (β*L) t K U * Real.sqrt (smallScale (2-α)) := by
  have hc := tuned_centered hN h g y
  have hp := (memLp_two_iff_integrable_sq hc.meas.aestronglyMeasurable).mpr hc.second
  exact (lip_diff (scaled_int hN h g y.region) hc.int hf).trans
    (integrable_abs_from_v ((scaled_L2 hN h g y.region).sub hp)
      (mul_pos (x.dev_pos ..) (sqrt_pos_of_pos y.step))
      ((tuned_residual hN h g y).trans (y.dev_sq g.energy)))

theorem scaled_normal (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L (x.margin (2-α))) (g : Control t B H U)
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α))
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (scaled hN h g y.region ω) ∂P) - target (Real.sqrt (variance κ * area B 0 t)) f| ≤
      (1+Stein.m 1) * x.dev G ρ (β*L) t K U * Real.sqrt (smallScale (2-α)) +
        normalConstant * costFactor G ρ t H U c₀ * (2-α)^E := by
  have hv := sqrt_comparison (v_nn ..)
    (mul_nonneg (variance_pos y.region.below_critical).le (area_nn ..))
    (mul_nonneg (x.dev_pos ..).le (Real.sqrt_nonneg _))
    ((tuned_variance hN h g y).trans (y.dev_sq g.energy))
  have hh := (target_lip hf _ _).trans (mul_le_mul_of_nonneg_right hv (Stein.m_nonneg _))
  refine (abs_sub_le _ (∫ ω, f (tunedSum hN h g y ω) ∂P) _).trans ?_
  refine (add_le_add (tuned_lip hN h g y hf)
    ((abs_sub_le _ _ _).trans (add_le_add (tuned_normal hN h g y hf) hh))).trans_eq ?_
  ring

end NonlinearEW.Positive
