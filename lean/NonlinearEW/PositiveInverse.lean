import NonlinearEW.PositiveIntegral

/-!
# Inverting the exponential integral on its natural domain

Here `z` is the series variable, so the manuscript's `A_g` is `A (g / (4 * π))`.
All equations involving the inverse are restricted to the subcritical interval.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace NonlinearEW.Positive

def shift (x : ℝ) := E1 x + log x + eulerMascheroniConstant

def point (x : ℝ) := exp (-eulerMascheroniConstant - E1 x)

theorem shift_at_zero : Tendsto shift (𝓝[>] 0) (𝓝 0) := by
  simpa [shift] using! E1_at_zero.add_const eulerMascheroniConstant

theorem hasDerivAt_shift {x : ℝ} (hx : 0 < x) :
    HasDerivAt shift ((1 - exp (-x)) / x) x := by
  convert! ((hasDerivAt_E1 hx).add (hasDerivAt_log hx.ne')).add_const eulerMascheroniConstant using 1
  simp only [div_eq_mul_inv]
  ring

theorem strictMonoOn_shift : StrictMonoOn shift (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx =>
    (hasDerivAt_shift hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(hasDerivAt_shift h).deriv]
  exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))) h

theorem shift_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ shift x := by
  refine le_of_tendsto shift_at_zero ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact (strictMonoOn_shift hy.1 hx hy.2).le

theorem shift_le {x : ℝ} (hx : 0 < x) : shift x ≤ x := by
  have hd : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun s => s - shift s) (1 - (1 - exp (-y)) / y) y :=
    fun y hy => (hasDerivAt_id' y).sub (hasDerivAt_shift hy)
  have hm : MonotoneOn (fun s => s - shift s) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun y hy =>
      (hd y hy).continuousAt.continuousWithinAt) (fun y hy =>
      (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have h : 0 < y := interior_subset hy
    rw [(hd y h).deriv, sub_nonneg, div_le_iff₀ h]
    linarith [add_one_le_exp (-y)]
  have ht : Tendsto (fun s => s - shift s) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht'.sub shift_at_zero
  apply sub_nonneg.mp
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact hm hy.1 hx hy.2.le

theorem point_pos (x : ℝ) : 0 < point x := exp_pos _

theorem point_lt_radius {x : ℝ} (hx : 0 < x) : point x < radius :=
  exp_lt_exp.mpr (sub_lt_self _ (E1_pos hx))

theorem point_shift {x : ℝ} (hx : 0 < x) : x = point x * exp (shift x) := by
  rw [point, shift, ← exp_add, show -eulerMascheroniConstant - E1 x +
    (E1 x + log x + eulerMascheroniConstant) = log x by ring, exp_log hx]

theorem point_at_zero : Tendsto point (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.div shift_at_zero.rexp (exp_pos _).ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (div_eq_iff (exp_pos _).ne').mpr (point_shift hx)

theorem point_at_top : Tendsto point atTop (𝓝 radius) := by
  simpa [point, radius] using! (tendsto_E1_infty.const_sub (-eulerMascheroniConstant)).rexp

theorem strictMonoOn_point : StrictMonoOn point (Ioi 0) := by
  intro x hx y hy hxy
  exact exp_lt_exp.mpr (sub_lt_sub_left (strictAntiOn_E1 hx hy hxy) _)

theorem hasDerivAt_point {x : ℝ} (hx : 0 < x) :
    HasDerivAt point (point x * (exp (-x) / x)) x := by
  simpa [point] using! ((hasDerivAt_E1 hx).const_sub (-eulerMascheroniConstant)).exp

theorem point_surj {z : ℝ} (hz : z ∈ Ioo 0 radius) : ∃ x, 0 < x ∧ point x = z := by
  obtain ⟨a, ha, haz⟩ := (eventually_mem_nhdsWithin.and
    (point_at_zero.eventually (gt_mem_nhds hz.1))).exists
  obtain ⟨b, hb, hzb⟩ := ((eventually_gt_atTop a).and
    (point_at_top.eventually (lt_mem_nhds hz.2))).exists
  have hc : ContinuousOn point (Icc a b) := fun x hx =>
    (hasDerivAt_point (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hb.le hc (show z ∈ Ioo (point a) (point b)
    from ⟨haz, hzb⟩)
  exact ⟨x, lt_trans ha hx.1, he⟩

def A (z : ℝ) := if h : z ∈ Ioo 0 radius then (point_surj h).choose else 0

def C (z : ℝ) := A z * exp (A z)

def U (z : ℝ) := exp (A z)

@[simp] theorem A_zero : A 0 = 0 := by simp [A]
@[simp] theorem C_zero : C 0 = 0 := by simp [C]
@[simp] theorem U_zero : U 0 = 1 := by simp [U]

theorem A_pos {z : ℝ} (hz : z ∈ Ioo 0 radius) : 0 < A z := by
  rw [A, dite_eq_left hz]
  exact (point_surj hz).choose_spec.1

theorem C_pos {z : ℝ} (hz : z ∈ Ioo 0 radius) : 0 < C z := mul_pos (A_pos hz) (exp_pos _)
theorem U_pos (z : ℝ) : 0 < U z := exp_pos _

theorem point_A {z : ℝ} (hz : z ∈ Ioo 0 radius) : point (A z) = z := by
  rw [A, dite_eq_left hz]
  exact (point_surj hz).choose_spec.2

theorem E1_A {z : ℝ} (hz : z ∈ Ioo 0 radius) : E1 (A z) = log (radius / z) := by
  have h := congrArg log (point_A hz)
  rw [point, log_exp] at h
  rw [log_div radius_pos.ne' hz.1.ne', radius, log_exp]
  linarith

theorem A_unique {z x : ℝ} (hz : z ∈ Ioo 0 radius) (hx : 0 < x)
    (h : E1 x = log (radius / z)) : x = A z :=
  strictAntiOn_E1.injOn hx (A_pos hz) (h.trans (E1_A hz).symm)

private theorem A_mem {z : ℝ} (hz : z ∈ Ioo 0 radius) : A z ∈ Ioi 0 := A_pos hz

theorem strictMonoOn_A : StrictMonoOn A (Ioo 0 radius) := by
  intro z hz w hw hzw
  rw [← strictMonoOn_point.lt_iff_lt (A_mem hz) (A_mem hw), point_A hz, point_A hw]
  exact hzw

theorem continuousAt_A {z : ℝ} (hz : z ∈ Ioo 0 radius) : ContinuousAt A z := by
  have he : ∀ᶠ w in 𝓝 z, w ∈ Ioo 0 radius := Ioo_mem_nhds hz.1 hz.2
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : 0 < x
    · have hh : point x < z := by
        simpa [point_A hz] using strictMonoOn_point h (A_mem hz) hx
      filter_upwards [he, lt_mem_nhds hh] with w hw h'
      rw [← strictMonoOn_point.lt_iff_lt h (A_mem hw), point_A hw]
      exact h'
    · filter_upwards [he] with w hw
      exact lt_of_le_of_lt (not_lt.mp h) (A_pos hw)
  · have h := (A_pos hz).trans hx
    have hh : z < point x := by
      simpa [point_A hz] using strictMonoOn_point (A_mem hz) h hx
    filter_upwards [he, gt_mem_nhds hh] with w hw h'
    rw [← strictMonoOn_point.lt_iff_lt (A_mem hw) h, point_A hw]
    exact h'

theorem tendsto_A_zero : Tendsto A (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT radius_pos] with z hz
    exact hx.trans (A_pos hz)
  · filter_upwards [Ioo_mem_nhdsGT radius_pos, Ioo_mem_nhdsGT (point_pos x)] with z hz hz'
    rw [← strictMonoOn_point.lt_iff_lt (A_mem hz) hx, point_A hz]
    exact hz'.2

theorem tendsto_A_radius : Tendsto A (𝓝[<] radius) atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  by_cases h : 0 < x
  · filter_upwards [Ioo_mem_nhdsLT radius_pos, Ioo_mem_nhdsLT (point_lt_radius h)] with z hz hz'
    rw [← strictMonoOn_point.le_iff_le h (A_mem hz), point_A hz]
    exact hz'.1.le
  · filter_upwards [Ioo_mem_nhdsLT radius_pos] with z hz
    exact (not_lt.mp h).trans (A_pos hz).le

theorem hasDerivAt_A {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    HasDerivAt A (C z / z) z := by
  have hz' := hz.1
  have h := A_pos hz
  have hd := HasDerivAt.of_local_left_inverse (continuousAt_A hz) (hasDerivAt_point h)
    (mul_pos (point_pos _) (div_pos (exp_pos _) h)).ne'
    (show ∀ᶠ y in 𝓝 z, point (A y) = y from
      (eventually_mem_set.mpr (Ioo_mem_nhds hz.1 hz.2)).mono fun _ hy => point_A hy)
  rw [point_A hz, exp_neg] at hd
  convert hd using 1
  unfold C
  field_simp

theorem hasDerivAt_U {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    HasDerivAt U (U z * (C z / z)) z := (hasDerivAt_A hz).exp

theorem hasDerivAt_C {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    HasDerivAt C ((C z ^ 2 + C z * U z) / z) z := by
  convert! (hasDerivAt_A hz).mul (hasDerivAt_U hz) using 1
  unfold C U
  ring

end NonlinearEW.Positive
