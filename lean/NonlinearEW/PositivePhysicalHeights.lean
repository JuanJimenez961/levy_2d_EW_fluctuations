import NonlinearEW.PositiveLogarithms
import NonlinearEW.PositiveZeroHeights

/-!
# The image of the logarithmic length measure

Positive heights have density at most `1 / τ`. At height zero the
mass is at most `T`, since the chance of an exponential mark below
the gap length is at most that length.
-/
open MeasureTheory Real Set Filter Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

@[fun_prop] theorem measurable_height {A : Type} [MeasurableSpace A] {τ d E : A → ℝ}
    (hτ : Measurable τ) (hd : Measurable d) (he : Measurable E) :
    Measurable fun a => height (τ a) (d a) (E a) := by unfold height; fun_prop

theorem marks_below {d : ℝ} (hd : 0 < d) : marks (Iio d) ≤ ENNReal.ofReal d := by
  have h : marks (Iio d) + marks (Ici d) = 1 := by
    rw [← compl_Iio,measure_add_measure_compl measurableSet_Iio,marks_mass]
  rw [marks_tail hd.le] at h
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (exp (-d))) ENNReal.ofReal_ne_top
  rw [h,← ENNReal.ofReal_add hd.le (exp_pos _).le,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-d)])

theorem height_collapse {τ d E : ℝ} (hd : 0 < d) (he : 0 < E) (h : E ≤ d) :
    height τ d E = 0 := by
  rw [height,max_eq_left (Real.log_nonpos (div_nonneg he.le hd.le) ((div_le_one hd).mpr h)),
    mul_zero]

theorem gap_point_split {τ d : ℝ} (hd : 0 < d) (F : ℝ → ℝ≥0∞) :
    (∫⁻ E, ENNReal.ofReal d⁻¹ * F (height τ d E) ∂marks) ≤
      F 0 + ∫⁻ E, (Ioc 0 E).indicator (fun s => ENNReal.ofReal s⁻¹ * F (height τ s E)) d
        ∂marks := by
  let H (E : ℝ) := ENNReal.ofReal d⁻¹ * F (height τ d E)
  rw [← lintegral_add_compl _ (measurableSet_Iio (a := d))]
  refine add_le_add ?_ ?_
  · have he : (∫⁻ E in Iio d, H E ∂marks) =
        ENNReal.ofReal d⁻¹ * F 0 * marks (Iio d) := by
      rw [← setLIntegral_const]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio,ae_restrict_of_ae marks_ae] with E hE hE'
      unfold H
      rw [height_collapse hd hE' (le_of_lt hE)]
    refine he.le.trans ((mul_le_mul' le_rfl (marks_below hd)).trans (le_of_eq ?_))
    rw [mul_right_comm,← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),inv_mul_cancel₀ hd.ne',
      ENNReal.ofReal_one,one_mul]
  · rw [compl_Iio,← lintegral_indicator measurableSet_Ici]
    refine le_of_eq (lintegral_congr fun E => ?_)
    simp only [Set.indicator,mem_Ici,mem_Ioc,hd,true_and]

theorem gap_height_bound {τ T : ℝ} (hτ : 0 < τ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ d in Ioo 0 T, ∫⁻ E, ENNReal.ofReal d⁻¹ * F (height τ d E) ∂marks) ≤
      ENNReal.ofReal τ⁻¹ * ∫⁻ x, F x ∂heightLaw (ENNReal.ofReal (T * τ)) := by
  let H (d E : ℝ) := (Ioc 0 E).indicator (fun s => ENNReal.ofReal s⁻¹ * F (height τ s E)) d
  have hm : Measurable (uncurry H) := by
    unfold uncurry H
    simp only [Set.indicator,mem_Ioc]
    exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst (β := ℝ))).inter
      (measurableSet_le measurable_fst measurable_snd)) (by fun_prop) measurable_const
  calc
    _ ≤ ∫⁻ d in Ioo 0 T, F 0 + ∫⁻ E, H d E ∂marks := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd
      exact gap_point_split hd.1 F
    _ ≤ ENNReal.ofReal T * F 0 + ENNReal.ofReal τ⁻¹ * ∫⁻ x in Ici 0, F x := by
      rw [lintegral_add_left measurable_const,setLIntegral_const,Real.volume_Ioo,sub_zero,mul_comm
        (F 0)]
      refine add_le_add le_rfl ((lintegral_mono_set (Set.subset_univ _)).trans ?_)
      rw [Measure.restrict_univ,lintegral_lintegral_swap hm.aemeasurable]
      have he : (fun E => ∫⁻ d, H d E) =ᵐ[marks] fun _ =>
          ENNReal.ofReal τ⁻¹ * ∫⁻ x in Ici 0, F x := by
        filter_upwards [marks_ae] with E hE
        unfold H
        rw [lintegral_indicator measurableSet_Ioc,logarithmic_gap hτ hE]
      rw [lintegral_congr_ae he,lintegral_const,marks_mass,mul_one]
    _ = _ := by
      rw [heightLaw,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac,
        mul_add,add_comm,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        mul_comm T,inv_mul_cancel_left₀ hτ.ne']

end NonlinearEW.Positive
