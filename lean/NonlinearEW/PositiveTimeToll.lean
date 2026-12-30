import NonlinearEW.PositiveHeatFlow

/-!
# Integrating the energy change in time

After adding a charge on the interval where the chain crosses the
starting time, the difference of the two squared energies is everywhere
nonnegative. Its integral is just the integral of the charge.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

namespace Datum
variable (a : Datum T H V)


def atStart (s d : ℝ) :=
  (Set.Ioc a.r (a.r+d)).indicator (fun _ => 2 * (H*(H*V))) s

def balance (s d : ℝ) := a.Q (s-d) - a.Q s + a.atStart s d

def toll (s d : ℝ) := 2 * H * a.balance s d

@[fun_prop] theorem atStart_meas {X : Type} [MeasurableSpace X] {s d : X → ℝ}
    (hs : Measurable s) (hd : Measurable d) :
    Measurable fun y => a.atStart (s y) (d y) := by
  have h : MeasurableSet {y | s y ∈ Set.Ioc a.r (a.r+d y)} :=
    (measurableSet_lt measurable_const hs).inter (measurableSet_le hs (hd.const_add _))
  exact measurable_const.indicator h

@[fun_prop] theorem toll_meas {X : Type} [MeasurableSpace X] {s d : X → ℝ}
    (hs : Measurable s) (hd : Measurable d) : Measurable fun y => a.toll (s y) (d y) := by
  unfold toll balance
  fun_prop

theorem atStart_nn (s d : ℝ) : 0 ≤ a.atStart s d := by
  have := a.H_nn
  have := a.V_nn
  exact indicator_nonneg (fun _ _ => by positivity) _

theorem balance_of_boundary (hs : a.r < s) (hd : s-d ≤ a.r) :
    a.Q s ≤ a.balance s d := by
  have he : s ∈ Set.Ioc a.r (a.r+d) := ⟨hs,by linarith⟩
  rw [balance,atStart,indicator_of_mem he]
  linarith [a.Q_le s,a.Q_nn (s-d)]

theorem balance_nn (s : ℝ) (hd : 0 ≤ d) : 0 ≤ a.balance s d := by
  by_cases hs : s ∈ Set.Ioo a.r a.t
  · rcases le_or_gt (s-d) a.r with h|h
    · exact (a.Q_nn s).trans (a.balance_of_boundary hs.1 h)
    · refine add_nonneg (sub_nonneg.mpr ?_) (a.atStart_nn _ _)
      rcases hd.eq_or_lt with rfl|h'
      · simp
      · exact a.Q_step h hs.2 h'
  · rw [balance,a.Q_zero hs,sub_zero]
    exact add_nonneg (a.Q_nn _) (a.atStart_nn _ _)

theorem toll_nn (s : ℝ) (hd : 0 ≤ d) : 0 ≤ a.toll s d :=
  mul_nonneg (mul_nonneg (by norm_num) a.H_nn) (a.balance_nn s hd)

theorem toll_le (s d : ℝ) : a.toll s d ≤ 6 * H * (H*(H*V)) := by
  have hH := a.H_nn
  have hV := a.V_nn
  have he : a.atStart s d ≤ 2 * (H*(H*V)) := by
    by_cases h : s ∈ Set.Ioc a.r (a.r+d)
    · exact (indicator_of_mem h _).le
    · rw [atStart,indicator_of_notMem h]
      positivity
  have hh : a.balance s d ≤ 3 * (H*(H*V)) := by
    unfold balance
    linarith [a.Q_le (s-d),a.Q_nn s]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*H by positivity)).trans_eq (by ring)

theorem boundary_step (hs : s-d ≤ a.r) (hd : 0 < d) :
    a.stepVar s d = ENNReal.ofReal (a.Q s) := by
  rw [stepVar,a.Q_real]
  refine lintegral_congr fun x => ?_
  have he : a.g (s-d) = 0 := by
    funext y
    simp [g,not_lt.mpr hs]
  simp only [he,Pi.zero_apply,zero_sub,eNorm_neg]
  rw [lintegral_mul_const _ (by fun_prop),heat_lintegral_eq_one hd,one_mul,← eNorm_pow,
    Real.eNorm_eq_ofReal (sq_nonneg _)]

theorem stepVar_le (hd : 0 < d) (s : ℝ) :
    a.stepVar s d ≤ ENNReal.ofReal (a.balance s d) := by
  by_cases ht : s < a.t
  · rcases le_or_gt (s-d) a.r with hr|hr
    · rw [a.boundary_step hr hd]
      by_cases hs : a.r < s
      · exact ENNReal.ofReal_le_ofReal (a.balance_of_boundary hs hr)
      · rw [a.Q_zero (fun h => hs h.1),ENNReal.ofReal_zero]
        exact bot_le
    · rw [a.stepVar_real hr ht hd]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (a.atStart_nn s d))
  · simp [stepVar,envelope,ht]

theorem displacement_toll (hd : 0 < d) (s : ℝ) :
    a.displacement s d ≤ ENNReal.ofReal (a.toll s d) := by
  have hH := a.H_nn
  rw [toll,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  exact (a.displacement_le hd s).trans (mul_le_mul_right (a.stepVar_le hd s) _)

theorem atStart_integrable (d : ℝ) : Integrable (fun s => a.atStart s d) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (show volume (Set.Ioc a.r (a.r+d)) ≠ ∞ by simp))

theorem toll_integrable (d : ℝ) : Integrable (fun s => a.toll s d) :=
  (((a.Q_integrable.comp_sub_right d).sub a.Q_integrable).add (a.atStart_integrable d)).const_mul _

theorem toll_integral (hd : 0 ≤ d) :
    (∫ s, a.toll s d) = 4 * H * (H*(H*V)) * d := by
  have hi : Integrable (fun s => a.Q (s-d) - a.Q s) :=
    (a.Q_integrable.comp_sub_right d).sub a.Q_integrable
  unfold toll balance
  rw [integral_const_mul,integral_add hi (a.atStart_integrable d),
    integral_sub (a.Q_integrable.comp_sub_right d) a.Q_integrable,
    integral_sub_right_eq_self,sub_self,zero_add]
  unfold atStart
  rw [integral_indicator measurableSet_Ioc,
    setIntegral_const,Measure.real,Real.volume_Ioc,add_sub_cancel_left,ENNReal.toReal_ofReal hd,
    smul_eq_mul]
  ring

theorem toll_mass (hd : 0 ≤ d) :
    (∫⁻ s, ENNReal.ofReal (a.toll s d)) = ENNReal.ofReal (4 * H * (H*(H*V)) * d) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (a.toll_integrable d)
    (ae_of_all _ (fun s => a.toll_nn s hd)),a.toll_integral hd]

end Datum
end NonlinearEW.Positive
