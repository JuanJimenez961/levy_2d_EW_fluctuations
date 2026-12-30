import NonlinearEW.TestedTop

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)


/-- The affine case includes f(x)=x. -/
def Affine : Prop := ∀ x y, D.f.f x - D.f.f y = D.f.df y * (x-y)

def oneCost (α β p : ℝ) := Profile.linearCost D.o.C (D.o.C*D.o.C)
  (∫ x, ‖D.o.terminal x‖) α β p D.o.time

theorem oneCost_nn (hα : 1<α) (hβ : 0≤β) (hp : α<p) (hp₂ : p<2) :
    0 ≤ D.oneCost α β p :=
  Profile.linearCost_nn D.o.nn (mul_nonneg D.o.nn D.o.nn) (integral_nonneg
    fun _ => norm_nonneg _) hα hβ D.o.pos hp hp₂

theorem affine_residual (haff : D.Affine) (N : Kernel Ω Profile.Z)
    (α β : ℝ) (k : ℕ) (ω : Ω) (x : Space 2) :
    D.cutField N α β k (x,ω) - D.linear α β (invLevel k) (N ω) x =
      D.m.topResidual D.o.terminal D.o.time α β (invLevel k) N (x,ω) -
      D.n.topResidual D.o.terminal D.o.time α β (invLevel k) N (x,ω) := by
  unfold Affine at haff
  simp only [cutField,delta,haff,uCut,linear,Profile.firstAverage,Profile.topResidual,
    Profile.step,Observation.terminal,D.df,← D.evolution D.o.pos]
  ring

theorem affine_estimate (haff : D.Affine)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α) (hβ : 0<β)
    (hp : α<p) (hp₂ : p<2) (hc : cost α β p D.o.time ≤ 1/4)
    (k : ℕ) :
    eLpNorm (D.observationCut N α β k -
        fluctScale α β • signedCut D.o.asTest α N (invLevel k)) 1 P ≤
      ENNReal.ofReal (2 * D.oneCost α β p) := by
  have ha := invLevel_pos k
  have h1 := inverse_le β k
  let G := fun (r : Profile) => r.topResidual D.o.terminal D.o.time α β (invLevel k) N
  have hi (r : Profile) : ∀ᵐ ω ∂P, Integrable (fun x => G r (x,ω)) :=
    r.topResidual_int hN hα hβ.le ha h1 D.o.terminal_meas D.o.terminal_int D.o.terminal_bdd D.o.pos
  have he (r : Profile) (hr : r.size = D.o.C) :
      (∫⁻ ω, ‖∫ x, G r (x,ω)‖ₑ ∂P) ≤ ENNReal.ofReal (D.oneCost α β p) := by
    have h := r.tested_l1 hN hα hβ.le ha h1 D.o.terminal_meas D.o.terminal_int
      D.o.terminal_bdd D.o.pos hp hp₂ hc
    rw [hr] at h
    exact h
  have hm : Measurable (fun ω => ‖∫ x, G D.m (x,ω)‖ₑ) :=
    (D.m.topResidual_meas D.o.time α β (invLevel k) N
      D.o.terminal_meas).stronglyMeasurable.integral_prod_left'.measurable.eNorm
  have hf := (D.observationCut_meas (N:=N) (α:=α) (β:=β) k).sub
    ((measurable_signedCut (N:=N) D.o.asTest α (invLevel k)).const_smul (fluctScale α β))
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, two_mul,
    ENNReal.ofReal_add (D.oneCost_nn hα hβ.le hp hp₂) (D.oneCost_nn hα hβ.le hp hp₂)]
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_add_left hm _).trans_le
    (add_le_add (he D.m rfl) (he D.n rfl)))
  filter_upwards [hi D.m, hi D.n, D.linear_integral hN hα (hp.trans hp₂) hβ ha] with ω im in' ii
  have hcut : (fun x => D.cutField N α β k (x,ω)) =
      fun x => (G D.m (x,ω)-G D.n (x,ω)) + D.linear α β (invLevel k) (N ω) x := by
    funext x
    exact sub_eq_iff_eq_add.mp (D.affine_residual haff N α β k ω x)
  change ‖(∫ x, D.cutField N α β k (x,ω)) - fluctScale α β *
    signedCut D.o.asTest α N (invLevel k) ω‖ₑ ≤ _
  have ih : Integrable (fun x => G D.m (x,ω)-G D.n (x,ω)) := im.sub in'
  rw [hcut, integral_add ih ii.1, ii.2, add_sub_cancel_right]
  rw [integral_sub im in']
  exact eNorm_sub_le

theorem affine_bound (haff : D.Affine)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α) (hβ : 0<β)
    (hp : α<p) (hp₂ : p<2) (hc : cost α β p D.o.time ≤ 1/4)
    {X : Ω → ℝ} (hX : IsIntegral D.o.asTest α N P X) :
    ∫ ω, |D.normalized N α β ω - X ω| ∂P ≤
      2 * D.oneCost α β p / fluctScale α β := by
  have hu := eLpNorm_L1_limit D.observation_meas (fun k => D.observationCut_meas k)
    (D.observation_l1 hN hα (hp.trans hp₂) hβ.le)
  exact normalized_l1 D.observation_meas hX.meas (fluctScale_pos hα (hp.trans hp₂) hβ)
    (mul_nonneg (by norm_num) (D.oneCost_nn hα hβ.le hp hp₂))
    (pass hu (hX.approx.comp inverse_levels)
      (D.affine_estimate haff hN hα hβ hp hp₂ hc))

end Data
end White
end NonlinearEW
