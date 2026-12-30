import NonlinearEW.SharpUpperBand
import NonlinearEW.MildBridge

/-!
# A parameter-uniform rate extracted from the Stein bounds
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

/-- Comparison of the normalized mark ceiling with the height used for the
uniform moment estimate. -/
lemma ceiling_le (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (h : M * fluctScale α β ≤ 1) : M * Stein.cutoff α ≤ cutHeight β := by
  have hs := fluctScale_pos hα h₂ hβ
  have he : β / fluctScale α β = noiseScale α := normalized_coupling hα h₂ hβ
  rw [Stein.cutoff,← he,inv_div,← mul_div_assoc,cutHeight]
  exact (div_le_div_of_nonneg_right h hβ.le).trans (by rw [one_div]; exact le_max_right _ _)

lemma scale_sq (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (h : fluctScale α β ≤ 1) :
    fluctScale α β ^ 2 ≤ g α (strength α β) * (2-α) := by
  have h₀ := fluctScale_pos hα h₂ hβ
  rw [← Real.rpow_two]
  refine (Real.rpow_le_rpow_of_exponent_ge h₀ h h₂.le).trans_eq ?_
  have he : fluctScale α β ^ α = strength α β / (2-α) :=
    scale_pow hα h₂ (strength_pos hα hβ).le
  rw [he,g]
  have ht := sub_pos.mpr h₂
  field_simp

lemma scale_rate (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (h : fluctScale α β ≤ 1) :
    fluctScale α β ≤ 2-α + g α (strength α β) := by
  have ht := sub_pos.mpr h₂
  have hg := g_pos h₂ (strength_pos hα hβ)
  nlinarith [scale_sq hα h₂ hβ h,sq_nonneg (2-α-g α (strength α β))]

lemma escape_rate (ha : 3/2 ≤ α) (h₂ : α < 2) (hβ : 0 < β) :
    escape D α β (Stein.cutoff α) ≤ 2*escapeCost D * (2-α) := by
  have hα : 1 < α := by linarith
  have h := escape_eq D hα h₂ hβ zero_le_one
  rw [one_mul,Real.one_rpow,mul_one] at h
  rw [h,mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (escapeCost_nn D)
  apply (div_le_iff₀ (sub_pos.mpr hα)).mpr
  nlinarith

def upperConst :=
  let C := Stein.factor (variance D)
  let A := 4 / Real.pi + 1
  1 + (2 * escapeCost D +
   ((1 + 4 * testCost D 1) * A +
    ((firstError D C * phiMass D +
      (2*C*(testCost D 1 + 4*B D)*A + 4*C*contraction D 1) * phiMass D) +
    (2*C*testCost D 1*A + 4*C*tangentCost D 1))))

lemma upperConst_pos (hv : 0 < variance D) : 0 < upperConst D := by
  unfold upperConst firstError
  dsimp only
  positivity [Stein.factor_pos hv,escapeCost_nn D,testCost_nn D zero_le_one,B_nn D,
    phiMass_nn D,contraction_nn D zero_le_one,tangentCost_nn D zero_le_one]

lemma total_rate (ha : 3/2 ≤ α) (h₂ : α < 2) (hβ : 0 < β)
    (hs : fluctScale α β ≤ 1) (hv : 0 < variance D)
    (hc : cost α β (mid α) D.t ≤ (4/Real.pi+1) * g α (strength α β)) :
    totalError D α β ≤ upperConst D * (2-α + g α (strength α β)) := by
  have hα : 1 < α := by linarith
  let L := 2-α + g α (strength α β)
  have hτ : 2-α ≤ L := le_add_of_nonneg_right (g_pos h₂ (strength_pos hα hβ)).le
  have hg : g α (strength α β) ≤ L := le_add_of_nonneg_left (sub_pos.mpr h₂).le
  have hn : 0 ≤ L := (sub_pos.mpr h₂).le.trans hτ
  have hσ := scale_rate hα h₂ hβ hs
  have he := (escape_rate D ha h₂ hβ).trans
    (mul_le_mul_of_nonneg_left hτ (by positivity [escapeCost_nn D]))
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hF := Stein.factor_pos hv
  have hB := B_nn D
  have ht := testCost_nn D zero_le_one
  have hp := phiMass_nn D
  have hq := contraction_nn D zero_le_one
  have hr := tangentCost_nn D zero_le_one
  unfold totalError bandError steinError linearError quadraticError mixedError
  let C := Stein.factor (variance D)
  have hc₀ : 0 ≤ C := hF.le
  have hu : 0 ≤ firstError D C := by unfold firstError; positivity
  calc
    _ ≤ 2 * escapeCost D * L +
        ((1 + 4 * testCost D 1) * ((4/Real.pi+1)*L) +
        ((firstError D C * (phiMass D * L) +
          (2*C*(testCost D 1+4*B D) * ((4/Real.pi+1)*L) + 4*C*contraction D 1*L)
            * phiMass D) +
          (2*C*(testCost D 1 * ((4/Real.pi+1)*L)) + 4*C*tangentCost D 1*L))) := by
      exact add_le_add he (add_le_add (mul_le_mul_of_nonneg_left hc' (by positivity))
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ hp) hu)
          (mul_le_mul_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left hc' (by positivity))
            (mul_le_mul_of_nonneg_left hσ (by positivity))) hp))
          (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' ht) (by positivity))
            (mul_le_mul_of_nonneg_left hσ (by positivity)))))
    _ ≤ _ := by
      unfold upperConst
      change _ ≤ (1+_) * L
      rw [add_mul 1 _ L,one_mul]
      refine le_add_of_nonneg_of_le hn (le_of_eq ?_)
      unfold C
      ring

lemma variance_positive (hh : 0 < ∫ x, D.h x) : 0 < variance D := by
  by_contra! h
  have hz := Flat.zero_of_variance_zero D (le_antisymm h (by positivity))
  exact hh.ne' (integral_eq_zero_of_ae hz)

end NonlinearEW.Sharp
