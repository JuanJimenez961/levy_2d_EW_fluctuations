import NonlinearEW.PositiveBothEnds

/-!
# Integrated error from moving the initial heat evolution

Off the retained cells we charge the discarded mass. On retained cells
the displacement error has integrated cost proportional to their span.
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

variable {m J : ℕ}

def retainedCharge (n : ℕ) (τ M b : ℝ) (u v : Row) :=
  retention n τ M b 0 T u v * ENNReal.ofReal (a.toll (u 0) (u 0-u n))

@[fun_prop] theorem retainedCharge_meas {X : Type} [MeasurableSpace X] {u v : X → Row}
    (n : ℕ) (τ M b : ℝ) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => a.retainedCharge n τ M b (u x) (v x) := by
  unfold retainedCharge
  fun_prop

theorem retainedCharge_le (h : Setup α β κ L b) (hn : n < m) :
    dataMass n α κ (β*L) T (a.retainedCharge n (2-α) (β*L) b) ≤
      ENNReal.ofReal (4 * H * (H*(H*V)) * (m * fromLog (2-α) 1 b)) *
      ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) := by
  let F (s : ℝ) (δ : Row) := ENNReal.ofReal (a.toll s (width n δ)) *
    strictDensity n α κ (β*L) b δ
  have hm : Measurable (uncurry F) := by
    unfold F uncurry
    fun_prop
  refine le_trans (b := ∫⁻ u, F (u 0) (internal n T u) ∂rowLaw volume (n+1)) ?_ ?_
  · refine lintegral_mono' Measure.restrict_le_self fun u => ?_
    unfold F
    rw [width_internal,strictDensity,← mul_assoc,← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun v => ?_
    by_cases hv : retained n (2-α) (β*L) b 0 T u v
    · have hs : StrictAt n (2-α) (β*L) b (internal n T u) v :=
        hv.2.congr (fun _ hi => internal_eq _ _ hi) (fun _ _ => rfl)
      rw [retainedCharge,retention,indicator_of_mem hv,strictShape,indicator_of_mem hs,
        shape,internal,reciprocal_erase_last,Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · rw [retainedCharge,retention,indicator_of_notMem hv,zero_mul,mul_zero]
      exact bot_le
  rw [internal_volume n T hm,lintegral_lintegral_swap hm.aemeasurable,
    ← strictDensity_total n h.upper h.strength h.cap_pos h.margin,
    ← lintegral_const_mul _ (strictDensity_meas _ _ _ _ _)]
  refine lintegral_mono fun δ => ?_
  unfold F
  rw [lintegral_mul_const _ (by fun_prop)]
  by_cases hδ : strictDensity n α κ (β*L) b δ = 0
  · simp [hδ]
  have hh := strictDensity_support hδ
  rw [a.toll_mass (width_nonneg (fun i hi => (hh i hi).1))]
  have := a.H_nn
  have := a.V_nn
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((width_le (fun i hi => (hh i hi).2)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (fromLog_pos zero_lt_one _ _).le))
    (by positivity))) _

theorem charge_le (n m J : ℕ) [NeZero J] (τ M b : ℝ) (u v : Row) :
    a.charge n τ M u v ≤
      discard n m J τ M T b u v * ENNReal.ofReal (6*H*(H*(H*V))) +
      (if n < m then a.retainedCharge n τ M b u v else 0) := by
  by_cases hk : Kept n m J τ M T b u v
  · obtain ⟨j,hj⟩ := hk.2
    have hs := segment (a.pos.le.trans a.right) j
    have hr : retained n τ M b 0 T u v := ⟨fun i hi => hs.subset (hj.1 i hi),hj.2⟩
    rw [ite_eq_left hk.1,retainedCharge,retention,indicator_of_mem hr,one_mul,charge]
    refine le_add_left (mul_le_of_le_one_left bot_le ?_)
    rw [Real.eNorm_eq_ofReal (chi_nonneg ..)]
    exact pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr (chi_le_one ..))
  · rw [discard,keep,indicator_of_notMem hk,ENNReal.toReal_zero,sub_zero,charge]
    exact le_add_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (a.toll_le ..)) _)

theorem charge_mass (h : Setup α β κ L b) (n m J : ℕ) [NeZero J] :
    dataMass n α κ (β*L) T (a.charge n (2-α) (β*L)) ≤
      lostMass n m J α κ (β*L) T b * ENNReal.ofReal (6*H*(H*(H*V))) +
      (if n < m then ENNReal.ofReal (4*H*(H*(H*V)) * (m * fromLog (2-α) 1 b)) *
        ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) else 0) := by
  refine (dataMass_mono n α κ (β*L) T (a.charge_le n m J (2-α) (β*L) b)).trans ?_
  rw [dataMass_add n α κ (β*L) T (by unfold uncurry; split_ifs <;> fun_prop),
    dataMass_const n α κ (β*L) T (by unfold uncurry; fun_prop)]
  refine add_le_add le_rfl ?_
  split_ifs with hn
  · exact a.retainedCharge_le h hn
  · simp [dataMass]

end Datum
end NonlinearEW.Positive
