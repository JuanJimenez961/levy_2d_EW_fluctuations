import NonlinearEW.OrderedMixedError

/-!
# Comparison with the actual flat field at unit time

The comparison with the product takes place on the original Poisson
space, in mean square for the admissible chaos and in mean for the
restored solution. The normal comparison then uses Lipschitz tests.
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

open NonlinearEW.White (Profile)
open NonlinearEW.Positive (badConstant signedFactor)
open NonlinearEW.Thinning (lognormal)

def sourceCost (G : ℝ) := |16 * badConstant 0 1 + 4*(1+1)| * √G

lemma sourceCost_nn (G : ℝ) : 0 ≤ sourceCost G := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg G)

namespace Plan
variable (p : Plan G D c)

def bound := sourceCost G + majorant p.squareCost + p.replacement

lemma bound_pos : 0 < p.bound :=
  add_pos (add_pos_of_nonneg_of_pos (sourceCost_nn G) (majorant_pos _)) p.replacement_pos

end Plan

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))

def Y := r.admissible.point hN Profile.flat 0

theorem Y_L2 : MemLp (r.Y hN) 2 P := (r.admissible.point_approx hN Profile.flat 0).2.1

theorem product_error :
    v P (fun ω => r.Y hN ω - r.product hN ω) ≤ p.squareCost * costScale κ (2-α) := by
  have h := r.strip.compare hN (p.mesh.orders (2-α)) (p.mesh.cells (2-α))
    r.admissible r.region (length (2-α))
  change v P (fun ω => r.Y hN ω - r.product hN ω) ≤
      secondError κ (minimumCap 1 G) (2-α) 1 G p.schedule.slack + r.factor hN 1 -
      2 * (p.accept (2-α) * r.factor hN (p.weight (2-α))) at h
  refine h.trans ?_
  unfold Plan.squareCost
  linarith [r.product_upper hN,r.weighted_upper hN,r.correction]

theorem Y_product :
    LipCost P (r.Y hN) P (r.product hN) (majorant p.squareCost * √(costScale κ (2-α))) := by
  have h := LipCost.of_square (r.product_L2 hN) (r.Y_L2 hN)
    (mul_pos (majorant_pos _) (Real.sqrt_pos_of_pos r.costScale_pos))
    ((r.product_error hN).trans (majorant_rate _ r.costScale_pos.le))
  intro f hf
  rw [abs_sub_comm]
  exact h f hf

include r in
theorem source_rate :
    approximationRate .point α κ (β * globalCap β (minimumCap 1 G) 1) 1 ≤
      sourceCost G * √(costScale κ (2-α)) := by
  have hm := Positive.minimumCap_one 1 G
  have hm' := zero_lt_one.trans_le hm
  have hx := Real.rpow_le_one_of_one_le_of_nonpos hm (sub_nonpos.mpr r.alpha.le)
  have hh := Real.rpow_pos_of_pos hm' (1-α)
  have hv := (Real.sqrt_le_sqrt r.costScale_le)
  have he : costScale κ (2-α) ≤ √G * √(costScale κ (2-α)) := by
    exact (Real.sq_sqrt r.costScale_pos.le).symm.trans_le
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _))
  rw [globalCap_scale r.beta,one_mul,approximationRate,signedFactor,ite_eq_right (by decide),
    sourceCost,mul_assoc _ (Real.sqrt _)]
  generalize 16 * badConstant 0 1 + 4*(1+1) = a
  calc
    _ ≤ |a| * κ * (minimumCap 1 G)^(1-α) * (2-α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self a) r.strength.le) hh.le) r.pos.le
    _ ≤ |a| * κ * (2-α) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (mul_nonneg (abs_nonneg _) r.strength.le) hx) r.pos.le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.costScale_ge.trans he) (abs_nonneg a)

theorem source_Y :
    LipCost P (Profile.flat.full N α β (1,0)) P (r.Y hN) (sourceCost G * √(costScale κ (2-α))) := by
  have hx := Profile.flat.full_int (q:=(1,0)) hN r.alpha r.beta.le zero_le_one
  have hy := (r.Y_L2 hN).integrable (by norm_num)
  have he := (r.admissible.point_approx hN Profile.flat 0).2.2.2.1
  rw [show Profile.flat.val (1,0) = 1 from rfl,one_mul] at he
  have hr := he.trans (ENNReal.ofReal_le_ofReal r.source_rate)
  intro f hf
  rw [abs_sub_comm]
  refine (Positive.Normal.lip_diff hy hx hf).trans ?_
  simp_rw [← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sourceCost_nn _) (Real.sqrt_nonneg _))).mp
    ((ofReal_integral_norm_eq_lintegral_eNorm (hy.sub hx)).trans_le hr)

include r hN in
theorem field :
    LipCost P (Profile.flat.full N α β (1,0)) (gaussianReal 0 1) (lognormal κ)
      (p.bound * √(costScale κ (2-α))) := by
  rw [Plan.bound,add_mul,add_mul]
  exact ((r.source_Y hN).trans (r.Y_product hN)).trans (r.product_rule hN)

end Run
end Rate
end NonlinearEW.Ordered
