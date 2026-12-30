import NonlinearEW.PositiveHeatPair

/-!
# A heat variance identity

Averaging a squared increment along a heat step exactly produces the
loss of squared energy in that step. The nonnegative form of the
identity allows use of Tonelli with either endpoint integrable.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator


theorem heat_two (hd : 0 < d) (x y : Plane) :
    halfHeat d x y ≤ 2 * heat d x y := by
  rw [halfHeat,planar_heat (by positivity),planar_heat hd,← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,show 2 * (2*π*d)⁻¹ = (2*π*(d/2))⁻¹ by field_simp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _))

theorem heat_centered_real (hd : 0 < d) (hm : Measurable φ)
    (hb : ∀ x, ‖φ x‖ ≤ H) (x : Plane) :
    evolve (fun y => (φ y - evolve φ d x)^2) d x + (evolve φ d x)^2 =
      evolve (fun y => (φ y)^2) d x := by
  let m := evolve φ d x
  have hi := int_density hd x
  have hp := hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb)
  have hs := hi.mul_bdd (hm.pow_const (2:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun y => show ‖φ y ^ 2‖ ≤ H^2 by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb y) _)
  have he (y : Plane) :
      NonlinearEW.density d x y * (φ y-m)^2 =
        NonlinearEW.density d x y * φ y ^ 2 -
        (NonlinearEW.density d x y * φ y) * (2*m) + NonlinearEW.density d x y * m^2 := by ring
  change (∫ y, NonlinearEW.density d x y * (φ y-m)^2) + m^2 = _
  simp_rw [he]
  have hu : Integrable (fun y => NonlinearEW.density d x y * φ y ^ 2 -
      NonlinearEW.density d x y * φ y * (2*m)) := hs.sub (hp.mul_const (2*m))
  rw [integral_add hu (hi.mul_const _),
    integral_sub hs (hp.mul_const _),integral_mul_const,integral_mul_const,integral_density hd]
  change evolve (fun y => φ y^2) d x - m * (2*m) + 1*m^2 + m^2 = _
  ring

theorem heat_centered (hd : 0 < d) (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ H) (x : Plane) :
    (∫⁻ y, heat d x y * ‖φ y - evolve φ d x‖ₑ ^ 2) + ENNReal.ofReal ((evolve φ d x)^2) =
      ∫⁻ y, heat d x y * ENNReal.ofReal (φ y ^ 2) := by
  have hs := evolve_nn (fun y => sq_nonneg (φ y - evolve φ d x)) d x
  have hh := congrArg ENNReal.ofReal (heat_centered_real hd hm hb x)
  rw [ENNReal.ofReal_add hs (sq_nonneg _),
    ofReal_evolve ((hm.sub_const _).pow_const (2:ℕ)) (fun y => sq_nonneg _)
      (C:=(H+H)^2) (fun y => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le ..).trans (add_le_add (hb y) (evolve_bound hm hb hd x))) _) hd,
    ofReal_evolve (hm.pow_const (2:ℕ)) (fun y => sq_nonneg _)
      (C:=H^2) (fun y => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb y) _) hd] at hh
  simp only [← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]
  exact hh

end NonlinearEW.Positive
