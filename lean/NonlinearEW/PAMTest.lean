import NonlinearEW.FirstIdentity

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)


def obsField (N : Kernel Ω Profile.Z) (α β : ℝ) (p : Space 2 × Ω) :=
  D.delta p.1 (D.u N α β (D.o.time,p.1) p.2)

def cutField (N : Kernel Ω Profile.Z) (α β : ℝ) (k : ℕ) (p : Space 2 × Ω) :=
  D.delta p.1 (D.uCut N α β k (D.o.time,p.1) p.2)

theorem delta_meas {F : Space 2 × Ω → ℝ} (hf : Measurable F) :
    Measurable (fun p => D.delta p.1 (F p)) := by
  have h := (measurable_evolve D.o.initMeas).comp
    (show Measurable (fun p : Space 2 × Ω => (D.o.time,p.1)) by fun_prop)
  exact (D.o.testMeas.comp measurable_fst).mul
    ((D.f.measurable.comp hf).sub (D.f.measurable.comp h))

theorem obs_meas : Measurable (D.obsField N α β) := by
  have hm (r : Profile) := (r.full_meas (N:=N) (α:=α) (β:=β)).comp
    (show Measurable (fun p : Space 2 × Ω => ((D.o.time,p.1),p.2)) by fun_prop)
  exact D.delta_meas ((hm D.m).sub (hm D.n))

theorem cut_meas (k : ℕ) : Measurable (D.cutField N α β k) := by
  have hm (r : Profile) := (r.top_meas (N:=N) (α:=α) (β:=β) (a:=invLevel k)).ennreal_toReal.comp
    (show Measurable (fun p : Space 2 × Ω => ((D.o.time,p.1),p.2)) by fun_prop)
  exact D.delta_meas ((hm D.m).sub (hm D.n))

theorem observation_meas : Measurable (D.observation N α β) :=
  (D.obs_meas (N:=N) (α:=α) (β:=β)).stronglyMeasurable.integral_prod_left'.measurable

def errorCost (α β p : ℝ) := D.f.C *
  (amount D.m α β p D.o.time + amount D.n α β p D.o.time)

theorem point_error (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0≤β) (hp : α<p) (hp2 : p<2) (hc : cost α β p D.o.time ≤ 1/4)
    (k : ℕ) (x : Space 2) :
    ∫⁻ ω, ‖D.cutField N α β k (x,ω) - D.linear α β (invLevel k) (N ω) x‖ₑ ∂P ≤
      ‖D.o.test x‖ₑ * ENNReal.ofReal (D.errorCost α β p) := by
  have hl : invLevel k ≤ 1 :=
    (antitone_nat_of_succ_le invLevel_anti (Nat.zero_le k)).trans (by simp [invLevel])
  have h := D.f.error D.m D.n hN hα hβ (invLevel_pos k) (hl.trans (height_ge β)) hp hp2 hc
    (D.o.time,x) D.o.pos.le le_rfl
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  apply lintegral_congr
  intro ω
  simp only [cutField,delta,uCut,linear,Profile.firstAverage, Observation.terminal,
    Profile.step, D.evolution D.o.pos,D.df]
  rw [← mul_sub, mul_assoc, ← mul_sub, eNorm_mul]
  simp only [Real.eNorm_eq_ofReal_abs]

theorem cut_error (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0<β) (hp : α<p) (hp2 : p<2) (hc : cost α β p D.o.time ≤ 1/4)
    (k : ℕ) :
    ∫⁻ ω, ‖D.observationCut N α β k ω -
        fluctScale α β * signedCut D.o.asTest α N (invLevel k) ω‖ₑ ∂P ≤
      (∫⁻ x, ‖D.o.test x‖ₑ) * ENNReal.ofReal (D.errorCost α β p) := by
  have hi := D.linear_integral hN hα (hp.trans hp2) hβ (invLevel_pos k)
  have hw := spatial_difference (D.cut_meas (α:=α) (β:=β) k)
    (D.linear_meas N α β (invLevel k)) (hi.mono fun _ h => h.1)
    D.o.testInt ENNReal.ofReal_ne_top (D.point_error hN hα hβ.le hp hp2 hc k)
  refine le_trans (lintegral_mono_ae ?_) hw
  filter_upwards [hi] with ω hω
  rw [hω.2]
  exact le_rfl

end Data
end White
end NonlinearEW
