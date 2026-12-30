import NonlinearEW.SteinODE

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

def m (v : ℝ≥0) := ∫ t, |t| ∂gaussianReal 0 v

theorem m_nonneg (v : ℝ≥0) : 0 ≤ m v := integral_nonneg fun _ => abs_nonneg _

theorem center_zero (v : ℝ≥0) (hf : LipschitzWith 1 f)
    (hc : ∫ t, f t ∂gaussianReal 0 v = 0) : |f 0| ≤ m v := by
  have he : (∫ x, f 0-f x ∂gaussianReal 0 v) = f 0 := by
    rw [integral_sub (integrable_const _) (lip_int hf (gaussian_int v)),hc]
    simp
  rw [← he]
  refine abs_integral_le_integral_abs.trans <| integral_mono
    ((integrable_const _).sub (lip_int hf (gaussian_int v))).abs (gaussian_int v).abs ?_
  intro t
  simpa only [Pi.sub_apply,zero_sub,abs_neg] using lip hf 0 t

theorem small_sol (hv : 0<v) (hf : LipschitzWith 1 f)
    (hc : ∫ t, f t ∂gaussianReal 0 v = 0) (hx : |x| ≤ 1) :
    |sol v f x| ≤ 2*m v / (v*ρ v 1) := by
  have hv' : 0 < (v:ℝ) := hv
  have hp : ρ v 1 ≤ ρ v x := by
    simp only [ρ,gaussianPDFReal,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_abs x, abs_nonneg x]
  have hb : |primitive v f x| ≤ 2*m v := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_le_integral (weighted hv hf).abs (ae_of_all _ fun _ => abs_nonneg _)).trans ?_
    have he : (∫ t, |ρ v t*f t|) = ∫ t, |f t| ∂gaussianReal 0 v := by
      rw [integral_gaussianReal_eq_integral_smul hv.ne']
      exact integral_congr_ae (ae_of_all _ fun t => by
        dsimp only
        rw [abs_mul,abs_of_pos (pos hv t)]; rfl)
    rw [he]
    have hi := (gaussian_int v).abs
    have hq := integral_mono (lip_int hf (gaussian_int v)).abs
      (hi.add (integrable_const |f 0|)) (fun t => growth hf t)
    simp only [Pi.add_apply,integral_add hi (integrable_const _),integral_const,
      probReal_univ, one_smul] at hq
    unfold m
    exact hq.trans (by linarith only [show |f 0| ≤ ∫ t, |t| ∂gaussianReal 0 v from center_zero v hf hc])
  have hm := m_nonneg v
  have hρ := pos hv 1
  rw [sol,abs_div,abs_of_pos (mul_pos hv' (pos hv x))]
  exact div_le_div₀ (by positivity) hb (by positivity) (mul_le_mul_of_nonneg_left hp hv'.le)

def c₀ (v : ℝ≥0) := 2*m v / (v*ρ v 1)
def c₁ (v : ℝ≥0) := (c₀ v + 1 + m v) / v
def bnd (v : ℝ≥0) := c₀ v + c₁ v + (v+1)*(2+m v)

theorem sol_bounds (hv : 0<v) (hf : LipschitzWith 1 f)
    (hc : ∫ t, f t ∂gaussianReal 0 v = 0) (x : ℝ) :
    |sol v f x| ≤ bnd v ∧ |slope v f x| ≤ bnd v ∧ |x| * |slope v f x| ≤ bnd v := by
  have hp := pos hv 1
  have hm := m_nonneg v
  have hv' : 0 < (v:ℝ) := hv
  have hp₀ : 0≤c₀ v := by unfold c₀; positivity
  have hp₁ : 0≤c₁ v := by unfold c₁; positivity
  have h₀ := center_zero v hf hc
  have hxf := growth hf x
  have hxf' := abs_nonneg (f 0)
  unfold bnd
  rcases le_total |x| 1 with hx|hx
  · have hs : |sol v f x| ≤ c₀ v := small_sol hv hf hc hx
    have hq : |slope v f x| ≤ c₁ v := by
      rw [slope,abs_div,abs_of_pos hv']
      apply div_le_div_of_nonneg_right _ hv'.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [abs_nonneg (sol v f x)]
    refine ⟨by nlinarith,by nlinarith,?_⟩
    nlinarith [abs_nonneg (slope v f x)]
  have hz := large_slope hv hf hc hx
  have hq : |slope v f x| ≤ 2 + m v := by nlinarith [abs_nonneg (slope v f x)]
  have hd : x*sol v f x = (v:ℝ)*slope v f x - f x := by
    unfold slope
    field_simp
    ring
  have hb := abs_sub (v*slope v f x) (f x)
  rw [← hd, abs_mul, abs_mul, abs_of_pos hv'] at hb
  have hs : |sol v f x| ≤ (v+1)*(2+m v) := by
    apply le_of_mul_le_mul_left _ (show 0 < |x| by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hq hv'.le,
      mul_le_mul_of_nonneg_right hx (show 0 ≤ (v:ℝ)*(2+m v)+m v by positivity)]
  exact ⟨by linarith,by nlinarith,by nlinarith⟩
end Stein
end NonlinearEW
