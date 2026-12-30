import NonlinearEW.PositiveInverse

/-!
# The coupling constant in the Gaussian limit

The normalization at zero, monotonicity and blow-up follow directly
from the inverse formula. No power-series assumption is used here.
-/
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace NonlinearEW.Positive

def density (z : ℝ) := if z = 0 then 1 else C z / z

def variance (g : ℝ) := density (g / (4 * π))

def sigma (g : ℝ) := √(variance g)

@[simp] theorem density_zero : density 0 = 1 := by simp [density]
@[simp] theorem variance_zero : variance 0 = 1 := by simp [variance]
@[simp] theorem sigma_zero : sigma 0 = 1 := by simp [sigma]

theorem A_shift {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    A z = z * exp (shift (A z)) := by
  simpa only [point_A hz] using point_shift (A_pos hz)

theorem le_A {z : ℝ} (hz : z ∈ Ioo 0 radius) : z ≤ A z :=
  calc
    z ≤ z * exp (shift (A z)) := le_mul_of_one_le_right hz.1.le
      (one_le_exp_iff.mpr (shift_nonneg (A_pos hz)))
    _ = A z := (A_shift hz).symm

theorem one_lt_U {z : ℝ} (hz : z ∈ Ioo 0 radius) : 1 < U z := one_lt_exp_iff.mpr (A_pos hz)

theorem U_sub_one_le_C {z : ℝ} (_hz : z ∈ Ioo 0 radius) : U z - 1 ≤ C z := by
  have h := one_sub_inv_le_log_of_pos (U_pos z)
  rw [U, log_exp] at h
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (A z)).le
  rw [sub_mul, inv_mul_cancel₀ (exp_pos _).ne', one_mul] at h'
  exact h'

theorem A_le_mul_U {z : ℝ} (hz : z ∈ Ioo 0 radius) : A z ≤ z * U z :=
  calc
    A z = _ := A_shift hz
    _ ≤ z * U z := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (shift_le (A_pos hz))) hz.1.le

theorem C_le_mul_U_sq {z : ℝ} (hz : z ∈ Ioo 0 radius) : C z ≤ z * U z ^ 2 := by
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A_le_mul_U hz) (U_pos z).le

theorem density_eq {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    density z = exp (shift (A z) + A z) := by
  rw [density, ite_eq_right hz.1.ne', C, exp_add, div_eq_iff hz.1.ne']
  exact (congrArg (· * exp (A z)) (A_shift hz)).trans (by ring)

theorem density_mul (z : ℝ) : density z * z = C z := by
  by_cases h : z = 0
  · simp [h]
  · rw [density, ite_eq_right h, div_mul_cancel₀ _ h]

theorem U_le_density {z : ℝ} (hz : z ∈ Ioo 0 radius) : U z ≤ density z := by
  rw [density_eq hz, U, exp_le_exp]
  exact le_add_of_nonneg_left (shift_nonneg (A_pos hz))

theorem strictMonoOn_U : StrictMonoOn U (Ioo 0 radius) :=
  fun _ hx _ hy h => exp_lt_exp.mpr (strictMonoOn_A hx hy h)

theorem strictMonoOn_C : StrictMonoOn C (Ioo 0 radius) :=
  fun _ hx _ hy h => mul_lt_mul_of_nonneg (strictMonoOn_A hx hy h) (strictMonoOn_U hx hy h)
    (A_pos hx).le (U_pos _).le

theorem strictMonoOn_density : StrictMonoOn density (Ico 0 radius) := by
  intro z hz w hw h
  have hw' : w ∈ Ioo 0 radius := ⟨hz.1.trans_lt h, hw.2⟩
  rcases hz.1.eq_or_lt with e | hp
  · subst z
    rw [density_zero]
    exact (one_lt_U hw').trans_le (U_le_density hw')
  have hz' : z ∈ Ioo 0 radius := ⟨hp, hz.2⟩
  rw [density_eq hz', density_eq hw', exp_lt_exp]
  exact add_lt_add (strictMonoOn_shift (A_pos hz') (A_pos hw')
    (strictMonoOn_A hz' hw' h)) (strictMonoOn_A hz' hw' h)

theorem tendsto_U_zero : Tendsto U (𝓝[>] 0) (𝓝 1) := by
  simpa using! tendsto_A_zero.rexp

theorem tendsto_C_zero : Tendsto C (𝓝[>] 0) (𝓝 0) := by
  simpa using! tendsto_A_zero.mul tendsto_U_zero

theorem tendsto_A_div_zero : Tendsto (fun z => A z / z) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto A (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_A_zero, by
      filter_upwards [Ioo_mem_nhdsGT radius_pos] with z hz
      exact A_pos hz⟩
  have h := (shift_at_zero.comp ht).rexp
  rw [exp_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT radius_pos] with z hz
  exact ((div_eq_iff hz.1.ne').mpr ((A_shift hz).trans (mul_comm _ _))).symm

theorem tendsto_density_zero : Tendsto density (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_A_div_zero.mul tendsto_U_zero
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT radius_pos] with z hz
  rw [density, ite_eq_right hz.1.ne', C, U, div_mul_eq_mul_div]

theorem tendsto_C_radius : Tendsto C (𝓝[<] radius) atTop :=
  tendsto_A_radius.atTop_mul_atTop₀ (tendsto_exp_atTop.comp tendsto_A_radius)

theorem tendsto_density_radius : Tendsto density (𝓝[<] radius) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_exp_atTop.comp tendsto_A_radius)
  filter_upwards [Ioo_mem_nhdsLT radius_pos] with z hz
  exact U_le_density hz

theorem A_remainder {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    A z - z ≤ z ^ 2 * U z ^ 2 := by
  calc
    _ ≤ z * (U z - 1) := by rw [mul_sub, mul_one]; exact sub_le_sub_right (A_le_mul_U hz) _
    _ ≤ z * (z * U z ^ 2) := mul_le_mul_of_nonneg_left
      ((U_sub_one_le_C hz).trans (C_le_mul_U_sq hz)) hz.1.le
    _ = _ := by ring

theorem A_expansion :
    (fun z => A z - z) =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [Ioo_mem_nhdsGT radius_pos, tendsto_U_zero.eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with z hz (h : U z < 2)
  rw [norm_of_nonneg (sub_nonneg.mpr (le_A hz)), norm_of_nonneg (sq_nonneg _)]
  refine (A_remainder hz).trans ?_
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [U_pos z]) (sq_nonneg _)

theorem subcritical {g : ℝ} (h : g ∈ Ioo 0 critical) :
    g / (4 * π) ∈ Ioo 0 radius := by
  have hp : 0 < 4 * π := by positivity
  exact ⟨div_pos h.1 hp, (div_lt_iff₀ hp).mpr ((mul_comm radius _).symm ▸ h.2)⟩

theorem A_characterization {g : ℝ} (h : g ∈ Ioo 0 critical) :
    0 < A (g / (4 * π)) ∧ E1 (A (g / (4 * π))) = log (critical / g) ∧
      ∀ x, 0 < x → E1 x = log (critical / g) → x = A (g / (4 * π)) := by
  have hz := subcritical h
  have he : radius / (g / (4 * π)) = critical / g := by
    rw [critical, div_div_eq_mul_div]
    ring
  rw [← he]
  exact ⟨A_pos hz, E1_A hz, fun _ hx => A_unique hz hx⟩

theorem variance_pos {g : ℝ} (hg : g ∈ Ico 0 critical) : 0 < variance g := by
  rcases hg.1.eq_or_lt with e | hp
  · simp [← e]
  · rw [variance, density_eq (subcritical ⟨hp, hg.2⟩)]
    exact exp_pos _

theorem sigma_pos {g : ℝ} (hg : g ∈ Ico 0 critical) : 0 < sigma g :=
  sqrt_pos_of_pos (variance_pos hg)

theorem sigma_sq {g : ℝ} (hg : g ∈ Ico 0 critical) : sigma g ^ 2 = variance g :=
  sq_sqrt (variance_pos hg).le

theorem sigma_formula {g : ℝ} (hg : g ∈ Ioo 0 critical) :
    sigma g ^ 2 = (4 * π / g) * A (g / (4 * π)) * exp (A (g / (4 * π))) := by
  rw [sigma_sq ⟨hg.1.le, hg.2⟩, variance, density, ite_eq_right (subcritical hg).1.ne',
    C, div_div_eq_mul_div]
  ring

theorem strictMonoOn_variance : StrictMonoOn variance (Ico 0 critical) := by
  have hsub : ∀ x ∈ Ico 0 critical, x / (4 * π) ∈ Ico 0 radius := by
    intro x hx
    rcases hx.1.eq_or_lt with e | he
    · simp [← e, radius_pos]
    exact Ioo_subset_Ico_self (subcritical ⟨he, hx.2⟩)
  exact fun x hx y hy hxy => strictMonoOn_density (hsub x hx) (hsub y hy)
    (div_lt_div_of_pos_right hxy (by positivity))

theorem strictMonoOn_sigma : StrictMonoOn sigma (Ico 0 critical) :=
  fun _ hx _ hy h => sqrt_lt_sqrt (variance_pos hx).le (strictMonoOn_variance hx hy h)

theorem tendsto_sigma_zero : Tendsto sigma (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => x / (4 * π)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ht'.div_const (4 * π)
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact div_pos hx (by positivity : (0:ℝ) < 4 * π)
  simpa using! (tendsto_density_zero.comp ht).sqrt

theorem tendsto_sigma_critical : Tendsto sigma (𝓝[<] critical) atTop := by
  have ht : Tendsto (fun x : ℝ => x / (4 * π)) (𝓝[<] critical) (𝓝[<] radius) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht' : Tendsto (fun x : ℝ => x) (𝓝[<] critical) (𝓝 critical) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h := ht'.div_const (4 * π)
      rwa [show critical / (4 * π) = radius from mul_div_cancel_left₀ _
        (by positivity : 4 * π ≠ 0)] at h
    · filter_upwards [Ioo_mem_nhdsLT critical_pos] with x hx
      exact (subcritical hx).2
  exact tendsto_sqrt_atTop.comp (tendsto_density_radius.comp ht)

end NonlinearEW.Positive
