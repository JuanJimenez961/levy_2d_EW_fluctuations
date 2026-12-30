import NonlinearEW.TestedBand

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Profile
variable (m : Profile)


variable {h : Space 2 → ℝ} {H : ℝ}

def highCost (M α β T : ℝ) := 4 * (massTop α β (cutHeight β)*T) * M

def topResidual (h : Space 2 → ℝ) (T α β a : ℝ)
    (N : Kernel Ω Z) (v : Space 2 × Ω) : ℝ :=
  h v.1 * ((m.top α β a (N v.2) (T,v.1)).toReal -
      m.real (T,v.1) - m.first α (weightTop β a) (N v.2) (T,v.1))

theorem topResidual_meas (T α β a : ℝ) (N : Kernel Ω Z) [IsSFiniteKernel N]
    (hh : Measurable h) : Measurable (m.topResidual h T α β a N) := by
  have hm := (m.top_meas (N:=N) (α:=α) (β:=β) (a:=a)).ennreal_toReal.comp
    (show Measurable (fun v : Space 2 × Ω => ((T,v.1),v.2)) by fun_prop)
  have hr := m.real_meas.comp (show Measurable (fun v : Space 2 × Ω => (T,v.1)) by fun_prop)
  exact (hh.comp measurable_fst).mul ((hm.sub hr).sub
    (field_meas T α N (measurable_weightTop β a) (F:=fun r _ => m.real r)
      (m.real_meas.comp measurable_fst)))

theorem topResidual_high (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β) (ht : 0<T)
    (h : Space 2 → ℝ) (x : Space 2) :
    ∫⁻ ω, ‖m.topResidual h T α β a N (x,ω) -
      h x * m.remainder α β a (T,x) (N ω)‖ₑ ∂P ≤
        ‖h x‖ₑ * ENNReal.ofReal (highCost m.size α β T) := by
  let q : SpaceTime 2 := (T,x)
  have hm := massTop_nonneg hα hβ (height_pos β)
  have hi := m.nn
  have h1 := remove_high m hN hα hβ ha ha1 q ht.le
  have h2 := first_high m hN hα hβ ha ha1 q ht.le
  have h3 := ((meas_top_real m α β a N q).sub (meas_band_real m α β a N q)).eNorm
  simp only [topResidual,remainder,← mul_sub,eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  refine mul_le_mul' le_rfl ?_
  simp_rw [sub_sub_sub_comm (_-m.real (T,x)) _ (_-m.real (T,x)) _, sub_sub_sub_cancel_right]
  refine (lintegral_mono (fun ω => eNorm_sub_le)).trans ?_
  dsimp only [Pi.sub_apply,q] at h3
  rw [lintegral_add_left h3]
  refine (add_le_add h1 h2).trans ?_
  have h4 := mul_le_mul' (le_refl (2*ENNReal.ofReal (massTop α β (cutHeight β)*q.1)))
    (m.bound q ht.le)
  refine (add_le_add h4 h4).trans_eq ?_
  unfold highCost
  rw [ENNReal.ofReal_mul (show 0 ≤ 4 * (massTop α β (cutHeight β) * T) by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  dsimp only [q]
  ring

theorem topResidual_int (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H) (ht : 0<T) :
    ∀ᵐ ω ∂P, Integrable (fun x => m.topResidual h T α β a N (x,ω)) := by
  have hi' := (spatial_bound ((m.topResidual_meas T α β a N hh).sub
    ((hh.comp measurable_fst).mul (m.remainder_meas T α β a N))) hi ENNReal.ofReal_ne_top
    (m.topResidual_high hN hα hβ ha ha1 ht h)).1
  filter_upwards [hi'.prod_left_ae, m.tested_remainder_eq hN hα hβ ha ha1 hh hi hH ht]
    with ω hω hω'
  exact (hω.add hω'.1).congr (ae_of_all _ fun x => sub_add_cancel _ _)


def linearCost (M H L α β p T : ℝ) :=
  L * highCost M α β T + (testAmount M H L α β p T)^(1/p)

theorem testAmount_nn {M L : ℝ} (hM : 0≤M) (hH : 0≤H) (hL : 0≤L)
    (hα : 1<α) (hβ : 0≤β) (ht : 0<T) (hp : α<p) (hp₂ : p<2) :
    0 ≤ testAmount M H L α β p T := by
  have hα₀ := zero_lt_one.trans hα
  have hc₀ := cost_nn hα hβ hp hp₂ ht.le
  unfold testAmount
  positivity [height_pos β, sub_pos.mpr hp]

theorem linearCost_nn {M L : ℝ} (hM : 0≤M) (hH : 0≤H) (hL : 0≤L)
    (hα : 1<α) (hβ : 0≤β) (ht : 0<T) (hp : α<p) (hp₂ : p<2) :
    0 ≤ linearCost M H L α β p T := by
  have he := testAmount_nn hM hH hL hα hβ ht hp hp₂
  unfold linearCost highCost
  positivity [massTop_nonneg hα hβ (height_pos β)]

theorem tested_l1 (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H) (ht : 0<T)
    (hp : α<p) (hp₂ : p<2) (hc : cost α β p T ≤ 1/4) :
    (∫⁻ ω, ‖∫ x, m.topResidual h T α β a N (x,ω)‖ₑ ∂P) ≤
       ENNReal.ofReal (linearCost m.size H (∫ x, ‖h x‖) α β p T) := by
  have hu := m.tested_remainder_eq hN hα hβ ha ha1 hh hi hH ht
  have he := spatial_difference (m.topResidual_meas T α β a N hh)
    ((hh.comp measurable_fst).mul (m.remainder_meas T α β a N))
    (hu.mono fun _ h => h.1) hi ENNReal.ofReal_ne_top
    (m.topResidual_high hN hα hβ ha ha1 ht h)
  have hm := m.testResidual_meas T α β a N hh
  have hp1 := hα.trans hp
  have hp0 := zero_lt_one.trans hp1
  have hL : 0 ≤ ∫ x, ‖h x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hT := testAmount_nn m.nn ((norm_nonneg _).trans (hH 0)) hL hα hβ ht hp hp₂
  have hM := m.nn
  have hh₁ : 0≤ highCost m.size α β T := by
    unfold highCost
    positivity [massTop_nonneg hα hβ (height_pos β)]
  unfold linearCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hL,
    ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine le_trans (b:=∫⁻ ω, ‖(∫ x, m.topResidual h T α β a N (x,ω)) -
        m.testResidual h T α β a N ω‖ₑ + ‖m.testResidual h T α β a N ω‖ₑ ∂P) ?_ ?_
  · refine lintegral_mono fun ω => ?_
    simpa only [sub_add_cancel] using eNorm_add_le
      ((∫ x, m.topResidual h T α β a N (x,ω)) - m.testResidual h T α β a N ω)
      (m.testResidual h T α β a N ω)
  rw [lintegral_add_right _ hm.eNorm, ← eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  refine add_le_add he ?_
  have hpe : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  apply (eLpNorm_le_eLpNorm_of_exponent_le hpe).trans
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
    ← ENNReal.ofReal_rpow_of_nonneg hT (by positivity : 0 ≤ 1/p)]
  exact ENNReal.rpow_le_rpow (m.tested_power hN hα hβ ha ha1 hh hi hH ht hp hp₂ hc)
    (by positivity)

end Profile
end White
end NonlinearEW
