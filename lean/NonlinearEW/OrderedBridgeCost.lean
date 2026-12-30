import NonlinearEW.OrderedPowerRange

/-!
# The two-interval convolution cost in the plane
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}

def bridgeCost (T r : ℝ) := 8 * Real.exp T * Real.Gamma (2-r)

lemma bridgeCost_pos (T : ℝ) (hr : r < 2) : 0 < bridgeCost T r :=
  mul_pos (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hr))

theorem bridge_convolution (hr : 1 < r) (hr' : r < 2) (hT : t-s ≤ T) (x y : Fin 2 → ℝ) :
    (∫⁻ u in Set.Ioo s t, ∫⁻ v, heat (t-u) x v ^ r * heat (u-s) v y ^ r) ≤
      ENNReal.ofReal (bridgeCost T r) * heat (t-s) x y ^ r := by
  have h₁ := sub_pos.mpr hr
  have h₂ : r - 1 < 1 := by linarith
  have h₃ : 0 ≤ r := zero_le_one.trans hr.le
  have h := lintegral_Ioo_bridge h₁.le h₂ zero_lt_one s t
  simp only [one_mul,div_one,Real.one_rpow,show 1-(r-1) = 2-r by ring] at h
  have he : 2 * Real.exp (t-s) * (4 * Real.Gamma (2-r)) ≤ bridgeCost T r := by
    have hg := Real.Gamma_pos_of_pos (sub_pos.mpr hr')
    unfold bridgeCost
    linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) hg.le]
  refine le_trans ?_ (mul_le_mul' (h.trans (ENNReal.ofReal_le_ofReal he)) le_rfl)
  rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg h₃ (heat_finite _ _ _))]
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
  have hm := lintegral_heat_rpow_mul_heat_rpow_le h₁.le
    (sub_pos.mpr hu.2) (sub_pos.mpr hu.1) x y
  rw [show 1+(r-1)=r by ring,show t-u+(u-s)=t-s by ring,
    show ((2:ℕ):ℝ)*(r-1)/2=r-1 by norm_num] at hm
  refine hm.trans (mul_le_mul' (le_mul_of_one_le_left' ?_) le_rfl)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp (sub_nonneg.mpr hu.1.le)])

end NonlinearEW.Ordered
