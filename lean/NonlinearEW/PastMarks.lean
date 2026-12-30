import NonlinearEW.PastPAM
import NonlinearEW.SteinMarks

/-! Recovering a linear tail bound from the convex test.
The estimate is uniform over large values of the heat integrand. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator


open Root
open Stein (low cutoff low_moment inverse_power)
variable {x H R z u w α a : ℝ}

lemma curvature_all (hx : |x| ≤ R) (hz : 0 ≤ z) :
    z^2 ≤ (1+z) * (cost R * test.rem x z) := by
  have hr := (abs_nonneg x).trans hx
  have hx' := (upper x).trans (add_le_add (le_refl 1) hx)
  have hy' : f (x+z) ≤ (1+z) * (2+R) := by
    nlinarith [upper (x+z),abs_add_le x z,abs_of_nonneg hz]
  have hid : z^2 = (f x * f (x+z) + (1+x*(x+z))) * (f x * test.rem x z) := by
    rw [rem_identity,← sq_sub_sq, square_identity,add_sub_cancel_left]
  rw [hid,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg _ _)
  have ht := (le_abs_self _).trans (tilt x (x+z))
  calc
    _ ≤ (2*(f x * f (x+z))) * f x :=
      mul_le_mul_of_nonneg_right (by linarith) (pos x).le
    _ ≤ (2*((1+R)*((1+z)*(2+R)))) * (1+R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hx' hy' (pos _).le (by positivity)) (by norm_num)) hx'
        (pos _).le (by positivity)
    _ = (1+z)*cost R := by unfold cost; ring

lemma curvature_linear (hx : |x| ≤ R) (hH : 0 < H) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hc : w * H ≤ 1) :
    (u - min u H) * w^2 * H ≤ 2 * cost R * test.rem x (w*u) := by
  have hR := cost_pos ((abs_nonneg x).trans hx)
  rcases le_total u H with hs | hs
  · rw [min_eq_left hs,sub_self,zero_mul,zero_mul]
    exact mul_nonneg (by positivity) (nonneg _ _)
  rw [min_eq_right hs]
  apply le_of_mul_le_mul_left _ (show 0 < 1+w*u by positivity)
  calc
    _ ≤ (1+w*u) * (u*w^2*H) := by gcongr; linarith
    _ = (H + w*H*u) * (w^2*u) := by ring
    _ ≤ (u + 1*u) * (w^2*u) := by gcongr
    _ = 2*(w*u)^2 := by ring
    _ ≤ 2 * ((1+w*u) * (cost R * test.rem x (w*u))) :=
      mul_le_mul_of_nonneg_left (curvature_all hx (mul_nonneg hw hu)) (by norm_num)
    _ = _ := by ring

def layer (α a H : ℝ) := low α (cutoff α / H) 2 - low α a 2

lemma layer_eq (ha : 0 < a) (hb : a ≤ cutoff α / H) :
    layer α a H z =
      if z ∈ Ioc a (cutoff α / H) then (noiseScale α * z)^2 else 0 := by
  simp only [layer,Pi.sub_apply,low,indicator,mem_Ioc]
  split_ifs <;> grind

lemma layer_int (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hH : 0 < H) :
    Integrable (layer α a H) (levyMeasure α) :=
  ((low_moment hα h₂ (div_pos (inv_pos.mpr (noiseScale_pos hα h₂)) hH)
    (n:=2) (by simpa using h₂)).1).sub
    (low_moment hα h₂ ha (n:=2) (by simpa using h₂)).1

theorem layer_limit (hα : 1 < α) (h₂ : α < 2) (hH : 0 < H) :
    Tendsto (fun a => ∫ z, layer α a H z ∂levyMeasure α) (𝓝[>] 0)
      (𝓝 ((1/H)^(2-α))) := by
  have hc : 0 < cutoff α := inv_pos.mpr (noiseScale_pos hα h₂)
  have hp := zero_lt_one.trans hα
  have ht := sub_pos.mpr h₂
  have hn : α < (↑(2:ℕ) : ℝ) := by simpa using h₂
  have hpow : Tendsto (fun a : ℝ => a^(2-α)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa only [id_eq, Real.zero_rpow ht.ne'] using
      ((continuousAt_id.tendsto.rpow_const (Or.inr ht.le)).mono_left (nhdsWithin_le_nhds
        (s:=Ioi (0:ℝ)) (a:=0)) : Tendsto _ _ (𝓝 ((0:ℝ)^(2-α))))
  have hm := low_moment hα h₂ (div_pos hc hH) hn
  have hi : ∫ z, low α (cutoff α/H) 2 z ∂levyMeasure α = (1/H)^(2-α) := by
    rw [hm.2,show cutoff α/H = cutoff α * (1/H) by ring,
      Real.mul_rpow hc.le (by positivity),mul_left_comm (noiseScale α^2),
      ← mul_assoc (noiseScale α^2), inverse_power hα h₂]
    push_cast
    field_simp
  have he := (hpow.const_mul (α / (2-α))).const_mul (noiseScale α^2)
  have h := tendsto_const_nhds (x:=(1/H)^(2-α)) |>.sub he
  simp only [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hl := low_moment hα h₂ (show 0 < a from ha) hn
  rw [layer, Pi.sub_def, integral_sub hm.1 hl.1,hi,hl.2]
  push_cast
  rfl

end NonlinearEW.Compensator
