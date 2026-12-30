import NonlinearEW.CorrectionEnergyMajorant

/-!
# Logarithms at arbitrarily small coupling

The weight g/(τ+g) is retained when the fluctuation scale a is raised
to the power τ. Even when a^τ itself need not tend to one, the weighted
difference does tend to zero.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open Real
open NonlinearEW.Positive (marks marks_ae marks_rpow fromLog fromLog_pos fromLog_vertical
  sizes sizes_dilation sizes_integral logarithmic_size)
namespace EnergyChange

def share (α β : ℝ) := g α (strength α β) / (2 - α + g α (strength α β))

include hα h₂ hβ in
lemma share_pos : 0 < share α β :=
  div_pos (g_pos h₂ (strength_pos hα hβ))
    (add_pos (sub_pos.mpr h₂) (g_pos h₂ (strength_pos hα hβ)))

include hα h₂ hβ in
lemma share_le : share α β ≤ 1 := by
  have ht := sub_pos.mpr h₂
  exact (div_le_iff₀ (add_pos ht (g_pos h₂ (strength_pos hα hβ)))).2
    (by rw [one_mul]; exact le_add_of_nonneg_left ht.le)

include hα h₂ hβ in
lemma share_tau : share α β * (2-α) ≤ g α (strength α β) := by
  have ht := sub_pos.mpr h₂
  have hk := g_pos h₂ (strength_pos hα hβ)
  rw [share,div_mul_eq_mul_div, div_le_iff₀ (add_pos ht hk)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk.le) hk.le

include hα h₂ hβ in
lemma share_log :
    |share α β * ((2-α) * log (fluctScale α β))| ≤
      |g α (strength α β) * log (g α (strength α β))| + |(2-α) * log (2-α)| := by
  have ht := sub_pos.mpr h₂
  have hk := g_pos h₂ (strength_pos hα hβ)
  have hv := (share_pos hα h₂ hβ).le
  have he : α * log (fluctScale α β) = log (g α (strength α β)) + log (2-α) := by
    rw [← log_rpow (fluctScale_pos hα h₂ hβ),← log_mul hk.ne' ht.ne']
    congr 1
    change scale α (strength α β) ^ α = _
    rw [scale_pow hα h₂ (strength_pos hα hβ).le,g]
    field_simp
  let r := share α β
  let k := g α (strength α β)
  calc
    _ ≤ |share α β * ((2-α) * log (fluctScale α β))| * α :=
      le_mul_of_one_le_right (abs_nonneg _) hα.le
    _ = |r * (2-α) * log k + r * ((2-α) * log (2-α))| := by
      conv_lhs => rhs; rw [← abs_of_pos (zero_lt_one.trans hα)]
      rw [←abs_mul]
      congr 1
      change r * ((2-α) * log (fluctScale α β)) * α = _
      calc
        _ = r * (2-α) * (α * log (fluctScale α β)) := by ring
        _ = _ := by rw [he]; unfold k; ring
    _ ≤ |r * (2-α) * log k| + |r * ((2-α) * log (2-α))| := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [abs_mul,abs_mul k,abs_of_nonneg (mul_nonneg hv ht.le),abs_of_pos hk]
        exact mul_le_mul_of_nonneg_right (share_tau hα h₂ hβ) (abs_nonneg _)
      · rw [abs_mul r,abs_of_nonneg hv]
        exact mul_le_of_le_one_left (abs_nonneg _) (share_le hα h₂ hβ)

lemma positive_part_error {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    |max 0 (z+w) - z| ≤ |w| := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact max_le (add_nonneg (abs_nonneg _) hz) (by linarith [le_abs_self w])
  · linarith [le_max_right (0:ℝ) (z+w),neg_le_abs w]

include hα h₂ hβ in
lemma duration_error (ha : fluctScale α β ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s M : ℝ) :
    |share α β * (duration α β M s x y - (x+y))| ≤
      |share α β * shift α β M s| +
      |share α β * ((2-α) * log (fluctScale α β))| * (x+y) := by
  let R := share α β
  let A := fluctScale α β ^ (2-α)
  let z := x+y
  let w := shift α β M s
  let t := (2-α) * log (fluctScale α β)
  have hz : 0 ≤ z := add_nonneg hx hy
  have ht := sub_pos.mpr h₂
  have h₀ := fluctScale_pos hα h₂ hβ
  have hu : A ≤ 1 := Real.rpow_le_one h₀.le ha ht.le
  have hv : 0 ≤ A := Real.rpow_nonneg h₀.le (2-α)
  have hL : |A-1| ≤ |t| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    have he : t + 1 ≤ A := by
      unfold A t
      rw [Real.rpow_def_of_pos h₀,mul_comm (2-α)]
      exact add_one_le_exp _
    linarith [neg_le_abs t]
  change |R * (A * max 0 (z+w) - z)| ≤ |R*w| + |R*t| * z
  rw [show A * max 0 (z+w) - z = A*(max 0 (z+w)-z) + (A-1)*z by ring,
    mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul A,abs_mul R w,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hu).trans
      (positive_part_error hz w)) (abs_nonneg _)
  · rw [← mul_assoc,abs_mul _ z,abs_of_nonneg hz,abs_mul R,abs_mul R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) hz

end EnergyChange
end NonlinearEW.Sharp.Expansion
