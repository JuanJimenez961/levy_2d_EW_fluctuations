import NonlinearEW.PAMLarge

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


variable (m : Profile)
theorem meas_band_real (α β a : ℝ) (N : Kernel Ω (Atom (Space 2))) [IsSFiniteKernel N]
    (q : SpaceTime 2) :
    Measurable (fun ω => (m.band α β a (N ω) q).toReal) :=
  ((m.band_meas (α:=α) (β:=β) (a:=a) (N:=N)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))).ennreal_toReal

theorem meas_top_real (α β a : ℝ) (N : Kernel Ω (Atom (Space 2))) [IsSFiniteKernel N]
    (q : SpaceTime 2) :
    Measurable (fun ω => (m.top α β a (N ω) q).toReal) :=
  ((m.top_meas (α:=α) (β:=β) (a:=a) (N:=N)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))).ennreal_toReal

theorem meas_first (α : ℝ) (N : Kernel Ω (Atom (Space 2))) [IsSFiniteKernel N]
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (q : SpaceTime 2) :
    Measurable (fun ω => m.first α w (N ω) q) :=
  measurable_compInt_kernel N (first_meas m hw q)

theorem nonlinear_L1 (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ‖(m.band α β a (N ω) q).toReal - m.real q -
      m.first α (weight β a (cutHeight β)) (N ω) q‖ₑ ∂P) ≤
      ENNReal.ofReal (cost α β p T) * (4 * ENNReal.ofReal m.size) := by
  let F := fun ω => (m.band α β a (N ω) q).toReal - m.real q - m.first α (weight β a (cutHeight β)) (N ω) q
  have hm : Measurable F := ((meas_band_real m _ _ _ N q).sub_const _).sub
    (meas_first m _ N (measurable_weight β a (cutHeight β)) q)
  have hp1 := hα.trans hp
  have hp0 := zero_lt_one.trans hp1
  have hc1 : ENNReal.ofReal (cost α β p T) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpe : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  rw [← eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  apply (eLpNorm_le_eLpNorm_of_exponent_le hpe).trans
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  apply (ENNReal.rpow_le_rpow (nonlinear_power m hN hα hβ ha ha1 hp hp2 hc q hq ht)
    (by positivity : 0≤1/p)).trans
  rw [← mul_assoc, ← sq, ← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine mul_le_mul' (ENNReal.rpow_le_self_of_le_one hc1 ?_)
    (mul_le_mul' ?_ le_rfl)
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ hp0]
    linarith
  · exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 4)
      ((div_le_iff₀ hp0).mpr (by linarith : (1:ℝ) ≤ 1*p))).trans_eq (ENNReal.rpow_one _)

/-- A common majorant for the errors used in the nonlinear Taylor bound. -/
def Profile.budget (m : Profile) (α β a p : ℝ) (n : Measure (Atom (Space 2))) (q : SpaceTime 2) :=
  let U := (m.band α β a n q).toReal
  let V := (m.top α β a n q).toReal
  let X := m.first α (weight β a (cutHeight β)) n q
  let Y := m.first α (weightTop β a) n q
  |V-U| + |Y-X| + |U-m.real q-X| + 4*|U-m.real q|^p

theorem budget_meas (q : SpaceTime 2) :
    Measurable fun ω => m.budget α β a p (N ω) q := by
  have ht := meas_top_real m α β a N q
  have hb := meas_band_real m α β a N q
  have hi := meas_first m α N (measurable_weight β a (cutHeight β)) q
  have hj := meas_first m α N (measurable_weightTop β a) q
  unfold Profile.budget
  exact (((continuous_abs.measurable.comp (ht.sub hb)).add
    (continuous_abs.measurable.comp (hj.sub hi))).add
      (continuous_abs.measurable.comp ((hb.sub_const _).sub hi))).add
        ((show Measurable (fun _ : Ω => (4 : ℝ)) from measurable_const).mul
          ((continuous_abs.measurable.comp (hb.sub_const (m.real q))).pow_const p))

theorem budget_nn (α β a p : ℝ) (n : Measure (Atom (Space 2))) (q : SpaceTime 2) :
    0 ≤ m.budget α β a p n q := by unfold Profile.budget; positivity


def amount (m : Profile) (α β p T : ℝ) :=
  4 * (massTop α β (cutHeight β) * T) * m.size + cost α β p T * (4 * m.size) +
    4 * (cost α β p T * (4 * (1+m.size)^2))

theorem amount_nn (hα : 1<α) (hβ : 0≤β) (hp : α<p) (hp2 : p<2) (hT : 0≤T) :
    0 ≤ amount m α β p T := by
  unfold amount
  positivity [m.nn, cost_nn hα hβ hp hp2 hT, massTop_nonneg hα hβ (height_pos β)]

theorem budget_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ENNReal.ofReal (m.budget α β a p (N ω) q) ∂P) ≤ ENNReal.ofReal (amount m α β p T) := by
  let U := fun ω => (m.band α β a (N ω) q).toReal
  let V := fun ω => (m.top α β a (N ω) q).toReal
  let X := fun ω => m.first α (weight β a (cutHeight β)) (N ω) q
  let Y := fun ω => m.first α (weightTop β a) (N ω) q
  have hU : Measurable U := meas_band_real m _ _ _ N _
  have hV : Measurable V := meas_top_real m _ _ _ N _
  have hX : Measurable X := meas_first m _ N (measurable_weight β a (cutHeight β)) _
  have hY : Measurable Y := meas_first m _ N (measurable_weightTop β a) _
  have h1 : Measurable (fun ω => ‖V ω - U ω‖ₑ) := (hV.sub hU).eNorm
  have h2 : Measurable (fun ω => ‖Y ω - X ω‖ₑ) := (hY.sub hX).eNorm
  have h3 : Measurable (fun ω => ‖U ω - m.real q - X ω‖ₑ) := ((hU.sub_const _).sub hX).eNorm
  have hαp := zero_lt_one.trans (hα.trans hp)
  have ht' := hq.trans ht
  have hm := m.nn
  have hk := cost_nn hα hβ hp hp2 ht'
  have hma := massTop_nonneg hα hβ (height_pos β)
  have e (ω) : ENNReal.ofReal (m.budget α β a p (N ω) q) =
      ‖V ω - U ω‖ₑ + ‖Y ω - X ω‖ₑ + ‖U ω - m.real q - X ω‖ₑ +
       4*‖U ω - m.real q‖ₑ^p := by
    unfold Profile.budget
    dsimp only [V,U,X,Y]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hαp.le]
    simp only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_ofNat]
  have hm2 : (ENNReal.ofReal m.size)^p ≤ ENNReal.ofReal ((1+m.size)^2) := by
    rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_two]
    have hsize : (1:ℝ≥0∞)≤ENNReal.ofReal (1+m.size) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith : m.size ≤ 1+m.size)) hαp.le).trans
      (ENNReal.rpow_le_rpow_of_exponent_le hsize hp2.le)
  simp_rw [e]
  rw [lintegral_add_left (show Measurable (fun ω => ‖V ω - U ω‖ₑ + ‖Y ω-X ω‖ₑ +
      ‖U ω-m.real q-X ω‖ₑ) from (h1.add h2).add h3),
    lintegral_add_left (show Measurable (fun ω => ‖V ω-U ω‖ₑ + ‖Y ω-X ω‖ₑ) from h1.add h2),
    lintegral_add_left h1,lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  unfold amount
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  have htD : 2 * ENNReal.ofReal (massTop α β (cutHeight β) * q.1) * m.val q ≤
      2 * ENNReal.ofReal (massTop α β (cutHeight β) * T) * ENNReal.ofReal m.size :=
    mul_le_mul' (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht hma))) (m.bound q hq)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (add_le_add ((remove_high m hN hα hβ ha ha1 q hq).trans htD)
      ((first_high m hN hα hβ ha ha1 q hq).trans htD)).trans_eq ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ 4 * (massTop α β (cutHeight β) * T) by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    ring
  · rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact nonlinear_L1 m hN hα hβ ha ha1 hp hp2 hc q hq ht
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hk,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl ((centered_power m hN hα hβ ha ha1 hp hp2 hc q hq ht).trans
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl hm2)))

end White
end NonlinearEW
