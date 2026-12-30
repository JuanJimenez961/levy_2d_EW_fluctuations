import NonlinearEW.PositiveTranslatedKernel

/-!
# Summability and stochastic transport for a bounded pair of end functions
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


theorem profile_bound (q : ℝ × Plane) (hq : 0 < q.1) :
    a.profile.val q ≤ ENNReal.ofReal H :=
  a.profile.bound q hq.le

theorem profile_end (h : FiniteEnd a.initial V) (s : ℝ) (hs : 0 < s) :
    (∫⁻ y, a.profile.val (s,y)) ≤ ENNReal.ofReal V := by
  refine le_trans ?_ (h.evolve a.initial_meas hs).enorm
  exact lintegral_mono fun y => by
    rw [a.profile_eq _ hs,Real.eNorm_eq_ofReal (evolve_nn a.nonneg _ _)]

theorem ends : SpatialEnds a.profile.val a.test (ENNReal.ofReal (H^2 * (H*V))) := by
  refine ⟨a.profile.heatFlow.measurable,a.test_meas,ENNReal.ofReal H,ENNReal.ofReal H,
    a.profile_bound,fun x => ?_,?_⟩
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (a.test_bound x)
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow a.H_nn,
    ENNReal.ofReal_mul a.H_nn]
  rcases a.finite with h|h
  · exact .inr ⟨_,a.profile_end h,le_rfl⟩
  · exact .inl ((mul_le_mul_left (mul_le_mul_right h.enorm _) _).trans_eq (mul_comm ..))

theorem pair_finite : FiniteEnd (fun y => a.test y * a.g a.t y) (H*V) := by
  rcases a.finite with h|h
  · exact (a.g_finite h a.t).mul_left a.H_nn a.test_meas a.test_bound
  · exact h.mul a.H_nn (by fun_prop) (a.g_bound a.t)

theorem mass : Ordered.testMass a.profile.val (a.t-a.r) a.test ≤ ENNReal.ofReal (H*V) := by
  refine le_trans ?_ a.pair_finite.enorm
  refine lintegral_mono fun y => ?_
  rw [eNorm_mul,Real.eNorm_eq_ofReal (a.g_nn _ _),a.profile_eq _ a.duration,
    g,ite_eq_left a.order]

theorem local_second (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    Ordered.SecondSeries (intensity 2 α) (a.t-a.r) (a.localFamily (2-α) β L) :=
  w.freeSeries a.ends ENNReal.ofReal_ne_top

theorem local_energy (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) (n : ℕ) :
    Ordered.squareMass (intensity 2 α) (a.t-a.r) (a.localFamily (2-α) β L) n =
      Ordered.squareMass (intensity 2 α) T (a.family (2-α) β L) n := by
  let F := a.localFamily (2-α) β L (n+1)
  have hh : Measurable F := (a.local_second w).meas _
  have he := (shiftClock α a.r).simplex_transport (n+1) a.t (hh.eNorm.pow_const (2:ℕ))
  have hs := Ordered.earlier_lintegral (μ := intensity 2 α)
    ((a.family_inside (2-α) β L n).of_nonzero (g := fun p => ‖a.family (2-α) β L (n+1) p‖ₑ ^ 2)
      fun _ hn hz => hn (by simp [hz])) a.right
  refine he.trans (Eq.trans ?_ hs.symm)
  exact lintegral_congr fun p => congrArg (fun x : ℝ => ‖x‖ₑ ^ 2)
    (congrFun (a.local_pull α (2-α) β L n) p)

theorem second (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    Ordered.SecondSeries (intensity 2 α) T (a.family (2-α) β L) :=
  ⟨a.family_meas _ _ _,Eq.trans_ne
    (tsum_congr fun n => (a.local_energy w n).symm) (a.local_second w).finite⟩

theorem series_translate (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    Ordered.series ((shiftClock α a.r).mecke hN) (a.local_second w).orders =
      Ordered.series hN (a.second w).orders := by
  unfold Ordered.series
  refine tsum_congr fun n => ?_
  have hF : Ordered.Square (Ordered.simplex (intensity 2 α) (n+1) T)
      (a.family (2-α) β L (n+1)) :=
    ⟨(a.second w).meas _,(a.second w).kernel_memLp n⟩
  have hG : Ordered.Square (Ordered.simplex (intensity 2 α) (n+1) ((shiftClock α a.r).clock a.t))
      (a.localFamily (2-α) β L (n+1)) :=
    ⟨(a.local_second w).meas _,(a.local_second w).kernel_memLp n⟩
  have h₁ := Lp.ext (hF.variable_earlier hN (a.family_inside _ _ _ _) a.right)
  have h₂ := Lp.ext (hG.variable_pull (a := shiftClock α a.r) (t := a.t) hN)
  have hp : (hG.pull (a := shiftClock α a.r) (t := a.t)).lp.toLp _ =
      (hF.earlier (a.family_inside _ _ _ _) a.right).lp.toLp _ := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq (a.local_pull α (2-α) β L n)).trans
      (MemLp.coeFn_toLp _).symm)
  rw [Ordered.Square.variableL2,Ordered.Square.variableL2,hp] at h₂
  exact h₂.trans h₁.symm

end Datum
end NonlinearEW.Positive
