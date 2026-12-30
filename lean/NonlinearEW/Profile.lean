import NonlinearEW.UniformPoisson
import NonlinearEW.PlanarClock
import StablePAM.Moments.SmallMarkBounds
import StablePAM.Solution.InitialProfile
import StablePAM.Solution.General

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-- A nonnegative bounded heat profile, including Borel initial functions. -/
structure Profile where
  val : SpaceTime 2 → ℝ≥0∞
  size : ℝ
  nn : 0 ≤ size
  heatFlow : IsHarmonic heat volume 0 val
  bound : ∀ q, 0 ≤ q.1 → val q ≤ ENNReal.ofReal size

/-- Retain marks up to 1/β when β is small. This balances the mark
moment against the cost of deleting the remaining large marks. -/
def cutHeight (β : ℝ) := max 1 β⁻¹

theorem height_ge (β : ℝ) : 1 ≤ cutHeight β := le_max_left _ _
theorem height_pos (β : ℝ) : 0 < cutHeight β := zero_lt_one.trans_le (height_ge β)

namespace Profile
variable (m : Profile)

def real (q : SpaceTime 2) := (m.val q).toReal

theorem finite (q : SpaceTime 2) (hq : 0≤q.1) : m.val q ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (m.bound q hq)

theorem real_le (q : SpaceTime 2) (hq : 0≤q.1) : m.real q ≤ m.size :=
  ENNReal.toReal_le_of_le_ofReal m.nn (m.bound q hq)

theorem real_meas : Measurable m.real := m.heatFlow.measurable.ennreal_toReal

def flat : Profile where
  val := fun _ => 1
  size := 1
  nn := zero_le_one
  heatFlow := isHarmonic_one 0
  bound := fun _ _ => by simp

def fromInitial (φ : Space 2 → ℝ) {C : ℝ} (hm : Measurable φ) (hC : 0≤C)
    (hle : ∀ x, φ x ≤ C) : Profile where
  val := initialProfile heat volume 0 (fun x => ENNReal.ofReal (φ x))
  size := C
  nn := hC
  heatFlow := isHarmonic_initialProfile isTransitionDensity_heat hm.ennreal_ofReal
  bound := by
    intro q hq
    unfold initialProfile
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hle _)
    unfold kprof
    rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (measurable_heat_right _ _)]
    apply (lintegral_mono (fun y => mul_le_mul' (ENNReal.ofReal_le_ofReal (hle y)) le_rfl)).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sub_zero,
      heat_lintegral_eq_one (lt_of_le_of_ne hq (Ne.symm h)),mul_one]

theorem fromInitial_real (φ : Space 2 → ℝ) {C : ℝ} (hm : Measurable φ) (hC : 0≤C)
    (hle : ∀ x, φ x ≤ C) (hnn : ∀ x, 0≤φ x) (q : SpaceTime 2) (hq : 0<q.1) :
    (fromInitial φ hm hC hle).real q = evolve φ q.1 q.2 := by
  simp only [real, fromInitial, initialProfile, ite_eq_right hq.ne', kprof, sub_zero]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (measurable_heat_right _ _),
    ← integral_toReal (hm.ennreal_ofReal.mul (measurable_heat_right q.1 q.2)).aemeasurable
      (ae_of_all _ (fun y => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [heat_eq]; exact ENNReal.ofReal_lt_top)))]
  unfold evolve density
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn y), mul_comm]

/-- Dominating the entire positive expansion, even for an infinite series. -/
theorem sol_dom (w : ℝ → ℝ≥0∞) (c : ℝ) (n : Measure (Atom (Space 2)))
    (q : SpaceTime 2) (hq : 0≤q.1) :
    sol heat w 0 m.val c n q ≤ ENNReal.ofReal m.size * sol heat w 0 (fun _ => 1) c n q := by
  have h (k : ℕ) (r : SpaceTime 2) (hr : 0≤r.1) :
      chain heat w 0 m.val n k r ≤ ENNReal.ofReal m.size * chain heat w 0 (fun _ => 1) n k r := by
    induction k generalizing r with
    | zero => simpa [chain] using m.bound r hr
    | succ k ih =>
      simp only [chain]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro z
      dsimp only
      by_cases ht : 0 < z.1
      · rw [mul_left_comm (ENNReal.ofReal m.size)]
        exact mul_le_mul' le_rfl (ih (z.1,z.2.1) ht.le)
      · simp [link,ht]
  unfold sol
  rw [mul_left_comm (ENNReal.ofReal m.size)]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun k => h k q hq

def band (α β a : ℝ) (n : Measure (Atom (Space 2))) (q : SpaceTime 2) :=
  sol heat (weight β a (cutHeight β)) 0 m.val (mass α β a (cutHeight β)) n q

def top (α β a : ℝ) (n : Measure (Atom (Space 2))) (q : SpaceTime 2) :=
  sol heat (weightTop β a) 0 m.val (massTop α β a) n q

theorem band_meas : Measurable fun u : SpaceTime 2 × Ω => m.band α β a (N u.2) u.1 :=
  measurable_sol_kernel heat _ 0 _ measurable_heat (measurable_weight _ _ _) m.heatFlow.measurable _ N

theorem top_meas : Measurable fun u : SpaceTime 2 × Ω => m.top α β a (N u.2) u.1 :=
  measurable_sol_kernel heat _ 0 _ measurable_heat (measurable_weightTop _ _) m.heatFlow.measurable _ N
end Profile

end White
end NonlinearEW
