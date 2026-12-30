import NonlinearEW.PastSlice
import NonlinearEW.PositiveHalfHeat

/-! Proofs for the planar transition density. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}


lemma measurable_density_at (t : ℝ) (x : Space 2) : Measurable (density t x) :=
  (measurable_heat_right _ _).ennreal_toReal

lemma density_bound (ht : 0 < t) (x y : Space 2) :
    ‖density t x y‖ ≤ (2 * Real.pi * t)⁻¹ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (density_nn _ _ _),density,
      Positive.planar_heat ht,ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by
      exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)))

lemma evolve_density (ht : 0 < t) (hs : 0 < s) (x y : Space 2) :
    evolve (density t x) s y = density (s+t) x y := by
  have he := ofReal_evolve (measurable_density_at t x) (density_nn _ _)
    (density_bound ht x) hs y
  simp_rw [density, ENNReal.ofReal_toReal (heat_ne_top _ _ _),
    show ∀ u, heat t x u = heat t u x from Positive.planar_symm _ _] at he
  rw [heat_chapman_kolmogorov hs ht, Positive.planar_symm _ y x] at he
  exact (ENNReal.toReal_ofReal (evolve_nn (density_nn t x) s y)).symm.trans
    (congrArg ENNReal.toReal he)

def height (δ : ℝ) := δ^2/(8*Real.pi)

lemma height_pos (hd : 0 < δ) : 0 < height δ := by unfold height; positivity

lemma square_majorant (ht : 0 < t) (δ : ℝ) (x y : Space 2) :
    density t x y * (height δ / t) = (δ * density (2*t) x y)^2 := by
  have h := congrArg ENNReal.toReal (Positive.heat_square (show 0 < 2*t by positivity) x y)
  simp only [Positive.halfHeat,Positive.heatUnit,ENNReal.toReal_pow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (4*Real.pi)⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*t)⁻¹),show 2*t/2 = t by ring] at h
  rw [mul_pow,density,density,h,height]
  ring

lemma clip_density (ht : 0 < t) (hd : 0 < δ) (x y : Space 2) :
    min (density t x y) (height δ / t) ≤ δ * density (2*t) x y := by
  have hp := density_nn t x y
  have hq := div_pos (height_pos hd) ht
  have hn := le_min hp hq.le
  refine (sq_le_sq₀ hn (mul_nonneg hd.le (density_nn _ _ _))).mp ?_
  rw [← square_majorant ht,_root_.sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hn hp

end Point
end NonlinearEW.Compensator
