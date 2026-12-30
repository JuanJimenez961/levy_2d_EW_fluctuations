import NonlinearEW.PAMTest

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)


theorem field_lip (x : Space 2) (u v : ℝ) :
    ‖D.delta x u - D.delta x v‖ₑ ≤ ‖D.o.test x‖ₑ * ENNReal.ofReal D.f.C * ‖u-v‖ₑ := by
  unfold delta
  rw [← mul_sub, sub_sub_sub_cancel_right, eNorm_mul, mul_assoc]
  apply mul_le_mul' le_rfl
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_mul D.f.nn]
  exact ENNReal.ofReal_le_ofReal (D.f.lip u v)

theorem field_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h₂ : α<2) (hβ : 0≤β) :
    Integrable (D.obsField N α β) (volume.prod P) := by
  let V := ENNReal.ofReal D.o.C
  have hf : V ≠ ∞ := ENNReal.ofReal_ne_top
  refine (spatial_bound D.obs_meas D.o.testInt
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=D.f.C))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf,hf⟩,hf⟩)) ?_).1
  intro x
  let q : SpaceTime 2 := (D.o.time,x)
  have hq : 0≤q.1 := D.o.pos.le
  let b := evolve D.o.initial D.o.time x
  have hz : D.delta x b = 0 := by simp [delta,b]


  have hb : ‖b‖ₑ ≤ V := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (evolve_bound D.o.initMeas D.o.initBdd D.o.pos x)
  have H (ω : Ω) : ‖D.obsField N α β (x,ω)‖ₑ ≤ ‖D.o.test x‖ₑ * ENNReal.ofReal D.f.C *
      ((‖D.m.full N α β q ω‖ₑ + ‖D.n.full N α β q ω‖ₑ) + ‖b‖ₑ) := by
    have hh := D.field_lip x (D.u N α β q ω) b
    rw [hz,sub_zero] at hh
    exact hh.trans (mul_le_mul' le_rfl (eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)))
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top),
    lintegral_add_right _ measurable_const,
    lintegral_add_left (D.m.full_at (N:=N) (α:=α) (β:=β) q).eNorm,
    D.m.full_enorm hN hα h₂ hβ hq,D.n.full_enorm hN hα h₂ hβ hq,
    lintegral_const,measure_univ,mul_one, ← mul_assoc]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add
    (D.m.bound q hq) (D.n.bound q hq)) hb)

theorem observation_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h₂ : α<2) (hβ : 0≤β) : Integrable (D.observation N α β) P :=
  (D.field_int hN hα h₂ hβ).integral_prod_right

def distance (N : Kernel Ω Profile.Z) (α β : ℝ) (k : ℕ) (p : Space 2 × Ω) :=
  D.cutField N α β k p - D.obsField N α β p

theorem distance_meas (k : ℕ) : Measurable (D.distance N α β k) :=
  (D.cut_meas k).sub D.obs_meas

def stepCost (r : Profile) (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β : ℝ)
    (q : SpaceTime 2) (k : ℕ) := ∫⁻ ω, ‖r.step N α β q k ω - r.full N α β q ω‖ₑ ∂P

theorem distance_le (N : Kernel Ω Profile.Z) [IsSFiniteKernel N] (P : Measure Ω)
    (α β : ℝ) (x : Space 2) (k : ℕ) :
    ∫⁻ ω, ‖D.distance N α β k (x,ω)‖ₑ ∂P ≤ ‖D.o.test x‖ₑ * ENNReal.ofReal D.f.C *
      (stepCost D.m N P α β (D.o.time,x) k + stepCost D.n N P α β (D.o.time,x) k) := by
  let q : SpaceTime 2 := (D.o.time,x)
  have h : Measurable fun ω => ‖D.m.step N α β q k ω - D.m.full N α β q ω‖ₑ :=
    ((D.m.top_at q).ennreal_toReal.sub (D.m.full_at q)).eNorm
  unfold stepCost
  rw [← lintegral_add_left h,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro ω
  refine (D.field_lip x (D.uCut N α β k q ω) (D.u N α β q ω)).trans (mul_le_mul' le_rfl ?_)
  unfold uCut u
  rw [sub_sub_sub_comm]
  exact eNorm_sub_le


theorem observation_l1 (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h₂ : α<2) (hβ : 0≤β) :
    Tendsto (fun k => ∫⁻ ω, ‖D.observationCut N α β k ω - D.observation N α β ω‖ₑ ∂P)
      atTop (𝓝 0) := by
  let V := ENNReal.ofReal D.o.C
  let A := ENNReal.ofReal D.f.C * ((V+V)+(V+V))
  have hv : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hv₂ : V+V ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hv,hv⟩
  have hA : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hv₂,hv₂⟩)
  let R := fun (k : ℕ) (x : Space 2) => ∫⁻ ω, ‖D.distance N α β k (x,ω)‖ₑ ∂P
  have hR (k : ℕ) (x : Space 2) : R k x ≤ ‖D.o.test x‖ₑ * A := by
    have hq : 0 ≤ ((D.o.time,x) : SpaceTime 2).1 := D.o.pos.le
    unfold A
    rw [← mul_assoc]
    exact (D.distance_le N P α β x k).trans (mul_le_mul' le_rfl (add_le_add
      (D.m.step_error_le hN hα h₂ hβ hq k) (D.n.step_error_le hN hα h₂ hβ hq k)))
  have hlim (x : Space 2) : Tendsto (fun k => R k x) atTop (𝓝 0) := by
    have hq : 0 ≤ ((D.o.time,x) : SpaceTime 2).1 := D.o.pos.le
    have H := ENNReal.Tendsto.const_mul
      ((D.m.full_l1 hN hα h₂ hβ hq).add (D.n.full_l1 hN hα h₂ hβ hq))
      (a:=‖D.o.test x‖ₑ * ENNReal.ofReal D.f.C)
      (Or.inr (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top))
    rw [zero_add,mul_zero] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => bot_le) (D.distance_le N P α β x)
  have hw := tendsto_lintegral_of_dominated_convergence (μ:=volume) (F:=R) (f:=fun _ => 0)
    (fun x => ‖D.o.test x‖ₑ * A)
    (fun k => (D.distance_meas k).eNorm.lintegral_prod_right')
    (fun k => ae_of_all _ (hR k))
    (by rw [lintegral_mul_const' _ _ hA]; exact ENNReal.mul_ne_top D.o.testInt.2.ne hA)
    (ae_of_all _ hlim)
  simp only [lintegral_zero] at hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => bot_le)
  intro k
  have hm := D.distance_meas (N:=N) (α:=α) (β:=β) k
  have hi := (spatial_bound hm D.o.testInt hA (hR k)).1
  have hj := D.field_int hN hα h₂ hβ
  change _ ≤ ∫⁻ x, ∫⁻ ω, ‖D.distance N α β k (x,ω)‖ₑ ∂P
  rw [lintegral_lintegral_swap (f:=fun x ω => ‖D.distance N α β k (x,ω)‖ₑ)
    hm.eNorm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hi.prod_left_ae, hj.prod_left_ae] with ω i₁ i₂
  have iF : Integrable (fun x => D.cutField N α β k (x,ω)) :=
    (i₁.add i₂).congr (ae_of_all _ (fun x => sub_add_cancel (D.cutField N α β k (x,ω))
      (D.obsField N α β (x,ω))))
  have h := eNorm_integral_le_lintegral_eNorm (μ:=volume) (fun x => D.distance N α β k (x,ω))
  unfold distance at h
  rw [integral_sub iF i₂] at h
  exact h

end Data
end White
end NonlinearEW
