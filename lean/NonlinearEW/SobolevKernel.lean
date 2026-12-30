import NonlinearEW.SobolevWhite
import Mathlib.Analysis.Real.Pi.Bounds
import NonlinearEW.SobolevMeasurable

/-!
# Planar heat kernels as localized L¹ and L² functions

We transport the StablePAM kernel to Euclidean coordinates. A Gaussian
envelope is retained in the source point, so taking a spatial square root
does not create an integrability problem on the infinite plane.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

abbrev Space2 := EuclideanSpace ℝ (Fin 2)

def toPlane : Space 2 ≃ᵐ Space2 := MeasurableEquiv.toLp 2 (Space 2)

lemma toPlane_volume : MeasurePreserving toPlane volume volume :=
  PiLp.volume_preserving_toLp (Fin 2)

namespace Planar

variable {w t r : ℝ}

def kernel (w : ℝ) (y x : Space2) := density w y.ofLp x.ofLp

lemma kernel_eq (hw : 0 < w) (y x : Space2) :
    kernel w y x = (2 * Real.pi * w)⁻¹ * Real.exp (-‖y-x‖^2 / (2*w)) := by
  rw [kernel,density,heat_eq,ENNReal.toReal_ofReal (by positivity),
    inv_pow,Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]

lemma kernel_nn (w : ℝ) (y x : Space2) : 0 ≤ kernel w y x := density_nn _ _ _

lemma kernel_le (hw : 0 < w) (y x : Space2) : kernel w y x ≤ w⁻¹ := by
  rw [kernel_eq hw]
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
  exact inv_anti₀ hw (le_mul_of_one_le_left hw.le (by linarith [Real.pi_gt_three]))

lemma kernel_meas : Measurable (fun p : ℝ × Space2 × Space2 => kernel p.1 p.2.1 p.2.2) := by
  have h := (measurable_density (d := 2)).comp
    (show Measurable (fun p : ℝ × Space2 × Space2 => (p.1,p.2.1.ofLp,p.2.2.ofLp)) from
      measurable_fst.prodMk (((WithLp.measurable_ofLp 2 (Space 2)).comp measurable_snd.fst).prodMk
        ((WithLp.measurable_ofLp 2 (Space 2)).comp measurable_snd.snd)))
  simpa only [kernel,Function.comp_def] using h

lemma kernel_int (hw : 0 < w) (y : Space2) : Integrable (kernel w y) :=
  (toPlane_volume.symm.integrable_comp_emb toPlane.symm.measurableEmbedding).mpr
    (int_density hw y.ofLp)

lemma kernel_mass (hw : 0 < w) (y : Space2) : (∫ x, kernel w y x) = 1 :=
  (toPlane_volume.symm.integral_comp toPlane.symm.measurableEmbedding
    (density w y.ofLp)).trans (integral_density hw y.ofLp)

def envelope (t : ℝ) (y : Space2) := Real.exp (-‖y‖^2 / (8*t))

lemma envelope_pos (t : ℝ) (y : Space2) : 0 < envelope t y := Real.exp_pos _

lemma envelope_le (ht : 0 < t) (y : Space2) : envelope t y ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

lemma envelope_int (ht : 0 < t) : Integrable (envelope t) := by
  have hp : 0 < 4*t := by positivity
  refine ((kernel_int hp 0).const_mul (2 * Real.pi * (4*t))).congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [kernel_eq hp,zero_sub,norm_neg,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
    show 2 * (4*t) = 8*t by ring]
  rfl

lemma kernel_tilt (hw : 0 < w) (ht : w ≤ t) (y x : Space2) :
    kernel w y x ≤ 2 * Real.exp (‖x‖^2 / (4*t)) * envelope t y * kernel (2*w) y x := by
  have ht' := hw.trans_le ht
  have hx : ‖y‖^2 ≤ 2 * ‖y-x‖^2 + 2 * ‖x‖^2 := by
    have h' : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
    nlinarith [sq_nonneg (‖y-x‖-‖x‖),norm_nonneg y]
  have h : -‖y-x‖^2 / (2*w) ≤
      ‖x‖^2 / (4*t) + -‖y‖^2 / (8*t) + -‖y-x‖^2 / (2*(2*w)) := by
    have h₁ : ‖y‖^2 / (8*t) ≤ ‖y-x‖^2 / (4*t) + ‖x‖^2 / (4*t) := by
      field_simp
      linarith
    have h₂ : ‖y-x‖^2 / (4*t) ≤ ‖y-x‖^2 / (4*w) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [show -‖y-x‖^2 / (2*w) = -2 * (‖y-x‖^2 / (4*w)) by ring,
      show -‖y-x‖^2 / (2*(2*w)) = -(‖y-x‖^2 / (4*w)) by ring,neg_div]
    linarith only [h₁,h₂]
  rw [kernel_eq hw,kernel_eq (by positivity : 0 < 2*w)]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (by positivity : 0 ≤ (2 * Real.pi * w)⁻¹)).trans_eq
  rw [Real.exp_add,Real.exp_add,envelope]
  field_simp

/-- A smooth compact window with a Gaussian tilt. -/
def Bounded (φ : Cutoff Space2) (t C : ℝ) :=
  0 ≤ C ∧ ∀ x, 2 * |φ.val x| * Real.exp (‖x‖^2 / (4*t)) ≤ C

lemma exists_bound (φ : Cutoff Space2) (t : ℝ) : ∃ C, Bounded φ t C := by
  let f := fun x => 2 * |φ.val x| * Real.exp (‖x‖^2 / (4*t))
  have hc : Continuous f := by
    have h := φ.smooth.continuous
    unfold f
    fun_prop
  have hs : HasCompactSupport f := ((φ.compact.comp_left (abs_zero : |(0:ℝ)|=0)).mul_left).mul_right
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C,(norm_nonneg _).trans (hC 0),fun x => (le_abs_self _).trans (hC x)⟩

variable {φ : Cutoff Space2} {C : ℝ}

lemma Bounded.le (h : Bounded φ t C) (ht : 0 < t) (x : Space2) : |φ.val x| ≤ C := by
  have he : 1 ≤ Real.exp (‖x‖^2 / (4*t)) := Real.one_le_exp_iff.mpr (by positivity)
  exact (show |φ.val x| ≤ 2 * |φ.val x| by linarith [abs_nonneg (φ.val x)]).trans
    ((le_mul_of_one_le_right (by positivity) he).trans (h.2 x))

def slice (φ : Cutoff Space2) (w : ℝ) (y x : Space2) : ℂ :=
  ((φ.val x * kernel w y x : ℝ) : ℂ)

lemma slice_norm (φ : Cutoff Space2) (w : ℝ) (y x : Space2) :
    ‖slice φ w y x‖ = |φ.val x| * kernel w y x := by
  rw [slice,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernel_nn _ _ _)]

lemma slice_meas (φ : Cutoff Space2) :
    Measurable (fun p : ℝ × Space2 × Space2 => slice φ p.1 p.2.1 p.2.2) :=
  Complex.continuous_ofReal.measurable.comp
    ((φ.smooth.continuous.measurable.comp measurable_snd.snd).mul kernel_meas)

lemma slice_int (φ : Cutoff Space2) (hw : 0 < w) (y : Space2) :
    Integrable (slice φ w y) := by
  obtain ⟨C,hC⟩ := φ.smooth.continuous.bounded_above_of_compact_support φ.compact
  have hm := (slice_meas φ).comp (show Measurable (fun x : Space2 => (w,y,x)) by fun_prop)
  simp only [Function.comp_def] at hm
  refine ((kernel_int hw y).const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [slice_norm]
  exact mul_le_mul_of_nonneg_right (hC x) (kernel_nn _ _ _)
lemma slice_cap (h : Bounded φ t C) (hw : 0 < w) (ht : w ≤ t) (y x : Space2) :
    ‖slice φ w y x‖ ≤ C * w⁻¹ := by
  rw [slice_norm]
  exact mul_le_mul (h.le (hw.trans_le ht) x) (kernel_le hw y x) (kernel_nn _ _ _) h.1

lemma slice_L2 (φ : Cutoff Space2) (hw : 0 < w) (y : Space2) :
    MemLp (slice φ w y) 2 volume := by
  obtain ⟨C,hC⟩ := exists_bound φ w
  have hi := slice_int φ hw y
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.mul_const (C * w⁻¹)).mono' (hi.norm.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_left (slice_cap hC hw le_rfl y x) (norm_nonneg _)

lemma slice_one_bound (h : Bounded φ t C) (hw : 0 < w) (ht : w ≤ t) (y : Space2) :
    (∫ x, ‖slice φ w y x‖) ≤ C * envelope t y := by
  have hp : 0 < 2*w := by positivity
  have hi := (kernel_int hp y).const_mul (C * envelope t y)
  have he : (∫ x, C * envelope t y * kernel (2*w) y x) = C * envelope t y := by
    rw [integral_const_mul,kernel_mass hp,mul_one]
  rw [← he]
  refine integral_mono (slice_int φ hw y).norm hi fun x => ?_
  rw [slice_norm]
  calc
    _ ≤ |φ.val x| * (2 * Real.exp (‖x‖^2 / (4*t)) * envelope t y * kernel (2*w) y x) :=
      mul_le_mul_of_nonneg_left (kernel_tilt hw ht y x) (abs_nonneg _)
    _ = 2 * |φ.val x| * Real.exp (‖x‖^2 / (4*t)) * envelope t y *
        kernel (2*w) y x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.2 x) (envelope_pos t y).le) (kernel_nn _ _ _)

lemma slice_two_bound (h : Bounded φ t C) (hw : 0 < w) (ht : w ≤ t) (y : Space2) :
    (∫ x, ‖slice φ w y x‖^2) ≤ C^2 * w⁻¹ * envelope t y := by
  have hi := (slice_int φ hw y).norm
  have hC := h.1
  calc
    _ ≤ ∫ x, C * w⁻¹ * ‖slice φ w y x‖ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (hi.const_mul _) (ae_of_all _ fun x => ?_)
      simp only [pow_two]
      exact mul_le_mul_of_nonneg_right (slice_cap h hw ht y x) (norm_nonneg _)
    _ = C * w⁻¹ * (∫ x, ‖slice φ w y x‖) := integral_const_mul _ _
    _ ≤ C * w⁻¹ * (C * envelope t y) :=
      mul_le_mul_of_nonneg_left (slice_one_bound h hw ht y) (by positivity)
    _ = _ := by ring

end Planar
end NonlinearEW.Sobolev
