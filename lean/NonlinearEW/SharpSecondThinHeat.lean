import NonlinearEW.SharpSecondThin

/-!
# Heat square mass in the lag-dependent spatial box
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
namespace Thin

variable {d r : ℝ}

def core := Real.exp (-1) / (2 * Real.pi)

lemma core_pos : 0 < core := by unfold core; positivity

def packet (α d : ℝ) (u : SpaceTime 2) :=
  (near α d u).indicator (fun v => (core / (u.1 - v.1))^2)

lemma packet_nn (α d : ℝ) (u v : SpaceTime 2) : 0 ≤ packet α d u v :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma heat_min {t : ℝ} {x y : Space 2} (ht : 0 < t)
    (hx : ‖y-x‖ ≤ Real.sqrt t) :
    core / t ≤ (heat t x y).toReal := by
  have hc (i : Fin 2) : (x i-y i)^2 ≤ t := by
    have hi := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg t)).mp hx i
    rw [Pi.sub_apply,Real.norm_eq_abs] at hi
    rw [sub_sq_comm,←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans_eq (Real.sq_sqrt ht.le)
  have hE : -1 ≤ -(∑ i, (x i-y i)^2)/(2*t) := by
    rw [le_div_iff₀ (by positivity),Fin.sum_univ_two]
    linarith [hc 0,hc 1]
  rw [Positive.planar_heat ht,ENNReal.toReal_ofReal (by positivity)]
  refine le_trans (b:=(2*Real.pi*t)⁻¹ * Real.exp (-1)) ?_
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity))
  unfold core
  apply le_of_eq
  field_simp

lemma packet_le (α d : ℝ) (u v : SpaceTime 2) :
    packet α d u v ≤ (heat (u.1-v.1) u.2 v.2).toReal ^ 2 := by
  by_cases hm : v ∈ near α d u
  · rw [packet,indicator_of_mem hm]
    have ht := (gap_pos α).trans_le hm.1.1
    exact pow_le_pow_left₀ (div_nonneg core_pos.le ht.le) (heat_min ht hm.2) _
  · rw [packet,indicator_of_notMem hm]
    exact sq_nonneg _

lemma packet_int (α d : ℝ) (u : SpaceTime 2) : Integrable (packet α d u) := by
  have hn : MeasurableSet (near α d u) :=
    (measurable_const.prodMk measurable_id) (near_meas α d)
  have hp : Measurable (packet α d u) :=
    (measurable_const.div (measurable_const.sub measurable_fst)).pow_const 2 |>.indicator hn
  let A := Icc (u.1-1) u.1 ×ˢ Metric.closedBall u.2 1
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hi : Integrable (A.indicator (fun _ => (core/gap α)^2)) :=
    (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.measurableSet
  refine hi.mono' hp.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (packet_nn _ _ _ _)]
  by_cases hv : v ∈ near α d u
  · have ht := (gap_pos α).trans_le hv.1.1
    have hs : u.1-v.1 ≤ 1 := hv.1.2.trans (min_le_left _ _)
    have hA' : v ∈ A := by
      refine ⟨⟨by linarith,by linarith⟩,?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hv.2.trans (Real.sqrt_le_one.mpr hs)
    rw [packet,indicator_of_mem hv,indicator_of_mem hA']
    exact pow_le_pow_left₀ (div_nonneg core_pos.le ht.le)
      (div_le_div_of_nonneg_left core_pos.le (gap_pos α) hv.1.1) _
  · rw [packet,indicator_of_notMem hv]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _



lemma spatial_packet (α d : ℝ) (u : SpaceTime 2) (s : ℝ) :
    (∫ x, packet α d u (s,x)) =
      (lag α d).indicator (fun t => 4 * core^2 * t⁻¹) (u.1-s) := by
  by_cases ht : u.1-s ∈ lag α d
  · have hp := (gap_pos α).trans_le ht.1
    have he : (fun x => packet α d u (s,x)) =
        (Metric.closedBall u.2 (Real.sqrt (u.1-s))).indicator
          (fun _ => (core / (u.1-s))^2) := by
      ext x
      simp [packet,indicator,near,ht,Metric.mem_closedBall,dist_eq_norm]
    rw [he,integral_indicator measurableSet_closedBall,setIntegral_const,Measure.real_def,
      Real.volume_pi_closedBall _ (Real.sqrt_nonneg _),Fintype.card_fin,ENNReal.toReal_ofReal
        (by positivity),smul_eq_mul,mul_pow,Real.sq_sqrt hp.le,indicator_of_mem ht]
    field_simp
    ring
  · simp [packet,near,indicator,ht]

lemma lag_le_width (hd : 0 < d) (h₂ : α < 2)
    (hlog : -1/2 ≤ (2-α)*Real.log (width d)) : gap α ≤ width d := by
  rw [← Real.log_le_log_iff (gap_pos α) (width_pos hd),gap,Real.log_exp,div_le_iff₀ (sub_pos.mpr h₂)]
  linarith

lemma packet_mass (hd : 0 < d) (h₂ : α < 2)
    (hlog : -1/2 ≤ (2-α)*Real.log (width d)) (u : SpaceTime 2) :
    2 * core^2 / (2-α) ≤ ∫ v, packet α d u v := by
  have ht := lag_le_width hd h₂ hlog
  have hn : (0:ℝ) ∉ uIcc (gap α) (width d) := by
    rw [uIcc_of_le ht]
    exact fun h => (gap_pos α).not_ge h.1
  rw [Measure.volume_eq_prod,integral_prod _ (packet_int α d u)]
  simp_rw [spatial_packet]
  rw [integral_sub_left_eq_self,lag,integral_indicator measurableSet_Icc,integral_const_mul,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht,integral_inv hn,
    Real.log_div (width_pos hd).ne' (gap_pos α).ne',gap,Real.log_exp]
  have hp := sub_pos.mpr h₂
  have hh : 1/2/(2-α) ≤ Real.log (width d) - -1/(2-α) := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hp]
    linarith
  exact le_trans (b:=4 * core^2 * (1/2/(2-α))) (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left hh (by positivity))


end Thin

end NonlinearEW.Sharp
