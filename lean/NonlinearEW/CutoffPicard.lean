import NonlinearEW.CutoffFixed
import StablePAM.Solution.PicardUniqueness

/-!
# Picard iteration uniformly over the complete range of lower cutoffs

For the flat profile the initial iterate is one, all iterates and the
solution have weighted norm at most two, and the error after n steps is
at most 2⁻ⁿ. The same bounds scale by the size of any bounded profile.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff
open StablePAM.CompensatedCompletion

private lemma half_two : ENNReal.ofReal (1/2) * 2 = 1 := by
  rw [← ENNReal.ofReal_ofNat (n:=2), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma half_absorb {S B : ℝ≥0∞} (hs : S ≠ ∞) (h : S ≤ B + ENNReal.ofReal (1/2) * S) :
    S ≤ 2 * B := by
  apply ENNReal.le_of_add_le_add_left hs
  refine (add_le_add h h).trans_eq ?_
  calc
    _ = ENNReal.ofReal (1/2) * 2 * S + 2 * B := by ring
    _ = _ := by rw [half_two,one_mul]

theorem solution_bound (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T) :
    weighted N P p (tilt α β L p) T (solution m α β b L) ≤ 2 * ENNReal.ofReal m.size := by
  have hr := (tilt_pos hα hβ hL.le hp hp2).le
  have hf := solution_finite m hN hα hβ hL hb hbL hp hp2 hr T
  apply half_absorb hf
  have he := weighted_congr p (tilt α β L p) (T:=T) fun q hq _ =>
    solution_fixed m hN hα (hp.trans hp2) hβ hL hb hbL q hq
  exact he.le.trans ((weighted_add (hα.trans hp)).trans (add_le_add
    (weighted_initial m (zero_lt_one.trans (hα.trans hp)) hr)
    (K_half hN hα hβ hL hb hbL hp hp2 hT (causal_solution m) hf)))

theorem solution_centered (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T) :
    weighted N P p (tilt α β L p) T (solution m α β b L - initial m) ≤ ENNReal.ofReal m.size := by
  have hr := (tilt_pos hα hβ hL.le hp hp2).le
  have hf := solution_finite m hN hα hβ hL hb hbL hp hp2 hr T
  have he (q : SpaceTime 2) (hq : 0 < q.1) (_ : q.1 ≤ T) :
      sample N (solution m α β b L - initial m) q =ᵐ[P]
        sample N (K α β b L (solution m α β b L)) q := by
    filter_upwards [solution_fixed m hN hα (hp.trans hp2) hβ hL hb hbL q hq] with ω hw
    change sample N (solution m α β b L) q ω - sample N (initial m) q ω = _
    rw [hw]
    exact add_sub_cancel_left _ _
  rw [weighted_congr p _ he]
  refine (K_half hN hα hβ hL hb hbL hp hp2 hT (causal_solution m) hf).trans
    ((mul_le_mul' le_rfl (solution_bound m hN hα hβ hL hb hbL hp hp2 hT)).trans_eq ?_)
  rw [← mul_assoc,half_two,one_mul]

/-- Starting at the free heat evolution, iterate the compensated operator. -/
def picard (m : Profile) (α β b L : ℝ) : ℕ → Input
  | 0 => initial m
  | n+1 => initial m + K α β b L (picard m α β b L n)

lemma causal_picard (m : Profile) (n : ℕ) : Causal (picard m α β b L n) := by
  induction n with
  | zero => exact causal_initial m
  | succ n ih => exact (causal_initial m).add ih.K

theorem picard_bound (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T) (n : ℕ) :
    weighted N P p (tilt α β L p) T (picard m α β b L n) ≤ 2 * ENNReal.ofReal m.size := by
  have hm := weighted_initial (P:=P) (N:=N) (T:=T) m (zero_lt_one.trans (hα.trans hp))
    (tilt_pos hα hβ hL.le hp hp2).le
  induction n with
  | zero =>
    rw [picard]
    exact hm.trans (le_mul_of_one_le_left' (by norm_num))
  | succ n ih =>
    have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) ih
    have hk := K_half hN hα hβ hL hb hbL hp hp2 hT (causal_picard m n) hf
    rw [picard]
    refine (weighted_add (hα.trans hp)).trans
      ((add_le_add hm (hk.trans (mul_le_mul' le_rfl ih))).trans_eq ?_)
    rw [← mul_assoc,half_two,one_mul,two_mul]

/-- Each step really is a compensated integral, including when the first
mark moment diverges at zero. -/
theorem picard_step (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (n : ℕ) (q : SpaceTime 2) (hq : 0 < q.1) :
    IsCompensatedLpIntegral N P (intensity 2 α) p
      (fieldLink (weight β b L) 0 q (picard m α β b L n))
      (fun ω => picard m α β b L (n+1) q (N ω) - m.real q) := by
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    (picard_bound m hN hα hβ hL hb hbL hp hp2 hq.le n)
  simp only [picard,Pi.add_apply,initial,add_sub_cancel_left]
  exact K_integral hN hα hβ hL hb hbL hp hp2 (tilt_pos hα hβ hL.le hp hp2).le hq.le
    (causal_picard m n) hf q hq le_rfl

/-- The geometric error holds uniformly in b, even at the two endpoints. -/
theorem picard_error (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T) (n : ℕ) :
    weighted N P p (tilt α β L p) T (picard m α β b L n - solution m α β b L) ≤
      ENNReal.ofReal (1/2)^n * ENNReal.ofReal m.size := by
  induction n with
  | zero =>
    rw [picard,pow_zero,one_mul,weighted_comm]
    exact solution_centered m hN hα hβ hL hb hbL hp hp2 hT
  | succ n ih =>
    let U := solution m α β b L
    let V := picard m α β b L n
    let J := K α β b L
    have hu := solution_finite m hN hα hβ hL hb hbL hp hp2 (tilt_pos hα hβ hL.le hp hp2).le T
    have hv := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      (picard_bound m hN hα hβ hL hb hbL hp hp2 hT n)
    have he (q : SpaceTime 2) (hq : 0 < q.1) (_ : q.1 ≤ T) :
        sample N (picard m α β b L (n+1) - U) q =ᵐ[P] sample N (J V - J U) q := by
      filter_upwards [solution_fixed m hN hα (hp.trans hp2) hβ hL hb hbL q hq] with ω hw
      change U q (N ω) = initial m q (N ω) + J U q (N ω) at hw
      change initial m q (N ω) + J V q (N ω) - U q (N ω) = J V q (N ω) - J U q (N ω)
      rw [hw,add_sub_add_left_eq_sub]
    rw [weighted_congr p _ he, pow_succ',mul_assoc]
    exact (K_sub_half hN hα hβ hL hb hbL hp hp2 hT (causal_picard m n) hv
      (causal_solution m) hu).trans (mul_le_mul' le_rfl ih)

/-- Uniform convergence of all the Picard sequences on a common horizon. -/
theorem picard_uniform (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T) :
    Tendsto (fun n => ⨆ b : Icc (0:ℝ) L, weighted N P p (tilt α β L p) T
      (picard m α β b.val L n - solution m α β b.val L)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1))
  simp only [ENNReal.ofReal_zero,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)] at h
  have he := ENNReal.Tendsto.mul_const h (b:=ENNReal.ofReal m.size) (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) ?_
  exact fun n => iSup_le fun b => picard_error m hN hα hβ hL b.property.1 b.property.2 hp hp2 hT n

/-- Identification with the positive series among all solutions of the
finite-mass equation with uniformly bounded first absolute moments. -/
theorem finite_unique (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    {V : Input} (hV : Causal V) {B : ℝ}
    (hB : ∀ q : SpaceTime 2, 0 ≤ q.1 → q.1 ≤ T → ∫⁻ ω, ‖V q (N ω)‖ₑ ∂P ≤ ENNReal.ofReal B)
    (he : ∀ q : SpaceTime 2, 0 ≤ q.1 → q.1 ≤ T → ∀ᵐ ω ∂P,
      V q (N ω) = m.real q + compInt (fieldLink (weight β b L) 0 q V) (intensity 2 α) (N ω))
    (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    sample N V q =ᵐ[P] m.bandAt N α β b L q := by
  let U := field m α β b L
  have hU : Causal U := causal_field m
  have hc := mass_nonneg hα hβ hb hbL
  have hm := lintegral_weight hα hβ hb hbL
  refine EventuallyEq.trans ?_ (sample_field m hN q)
  refine ae_eq_of_cutoff_mild hN (measurable_weight β b L) hc hm hV.meas hU.meas
    hV.past hU.past (B:=max B m.size) (m.nn.trans (le_max_right _ _))
    (T:=T) (fun u hu hut => (hB u hu hut).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    ?_ m.real he ?_ q hq ht
  · intro u hu _
    have h := lintegral_sol heat _ 0 _ hN isTransitionDensity_heat (measurable_weight β b L)
      m.heatFlow hc hm u hu
    refine le_trans (lintegral_mono_ae ?_) (h.le.trans
      ((m.bound u hu).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))))
    filter_upwards [ae_finitize_eq hN] with ω hw
    simp only [U,field,profileVersion,hw,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · intro u hu _
    have h := field_fixed m hN hα hβ hb hbL u hu
    filter_upwards [h,ae_finitize_eq hN] with ω he hw
    simpa only [sample,Pi.add_apply,K_pos hb,rawK,hw,initial] using he

end Cutoff
end NonlinearEW.White
