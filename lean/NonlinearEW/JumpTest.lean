import NonlinearEW.JumpFacts

/-! Real C¹ tests with bounded derivative and the Taylor remainder at a jump. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α t T : ℝ} {j : Input d}

structure Smooth where
  f : ℝ → ℝ
  df : ℝ → ℝ
  deriv : ∀ x, HasDerivAt f (df x) x
  cont : Continuous df
  K : ℝ
  nn : 0 ≤ K
  bound : ∀ x, ‖df x‖ ≤ K

namespace Smooth
variable (V : Smooth)

lemma continuous : Continuous V.f := continuous_iff_continuousAt.mpr fun x => (V.deriv x).continuousAt

def strip (T : ℝ) : WindowItoTest T where
  v _ := V.f
  vx _ := V.df
  vs _ _ := 0
  meas_v := V.continuous.measurable.comp measurable_snd
  meas_vx := V.cont.measurable.comp measurable_snd
  meas_vs := measurable_const
  cont_vx := (V.cont.comp continuous_snd).continuousOn
  cont_vs _ _ := continuous_const
  deriv_x _ _ := V.deriv
  time_increment _ _ _ _ _ _ := by simp
  bound := V.K
  bound_nonneg := V.nn
  bound_vx _ _ := V.bound
  bound_vs _ _ _ := by simpa using V.nn

theorem lipschitz (x z : ℝ) : ‖V.f (x+z)-V.f x‖ ≤ V.K * ‖z‖ := by
  have h := (V.strip 1).secant_mul_sub (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) x (x+z)
  rw [add_sub_cancel_left] at h
  change ‖(V.strip 1).v 1 (x+z)-(V.strip 1).v 1 x‖ ≤ _
  rw [← h,norm_mul]
  exact mul_le_mul_of_nonneg_right ((V.strip 1).norm_secant ⟨zero_le_one,le_rfl⟩ _ _) (norm_nonneg _)

def delta (T s x z : ℝ) := if s ∈ Ioc 0 T then V.f (x+z)-V.f x else 0
def slope (T s x z : ℝ) := if s ∈ Ioc 0 T then V.df x * z else 0
def rem (x z : ℝ) := V.f (x+z)-V.f x-V.df x*z

def apply (α T : ℝ) (j : Input d) : Input d :=
  fun z m => V.delta T z.1 (before α j z.1 m) (j z m)
def linear (α T : ℝ) (j : Input d) : Input d :=
  fun z m => V.slope T z.1 (before α j z.1 m) (j z m)

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem apply_admissible (hj : Admissible N P α j) (T : ℝ) :
    Admissible N P α (V.apply α T j) := by
  refine hj.transform (f:=V.delta T) ?_ V.nn ?_ ?_
  · exact Measurable.ite (measurable_fst measurableSet_Ioc)
      ((V.continuous.measurable.comp (measurable_snd.fst.add measurable_snd.snd)).sub
        (V.continuous.measurable.comp measurable_snd.fst)) measurable_const
  · intro s x z
    unfold delta
    split
    · exact V.lipschitz x z
    rw [norm_zero]; exact mul_nonneg V.nn (norm_nonneg _)
  · intro s x z h
    exact ite_eq_right fun hs => h.not_gt hs.1

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem linear_admissible (hj : Admissible N P α j) (T : ℝ) :
    Admissible N P α (V.linear α T j) := by
  refine hj.transform (f:=V.slope T) ?_ V.nn ?_ ?_
  · exact Measurable.ite (measurable_fst measurableSet_Ioc)
      ((V.cont.measurable.comp measurable_snd.fst).mul measurable_snd.snd) measurable_const
  · intro s x z
    unfold slope
    split
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (V.bound x) (norm_nonneg _)
    rw [norm_zero]; exact mul_nonneg V.nn (norm_nonneg _)
  · intro s x z h
    exact ite_eq_right fun hs => h.not_gt hs.1

def gain (α T : ℝ) (j : Input d) : Input d := V.apply α T j - V.linear α T j

lemma gain_eq (α T : ℝ) (j : Input d) (z : Jump d) (m : Env d) :
    V.gain α T j z m = if z.1 ∈ Ioc 0 T then V.rem (before α j z.1 m) (j z m) else 0 := by
  by_cases hs : z.1 ∈ Ioc 0 T <;> simp [gain,apply,delta,linear,slope,rem,hs]

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem gain_integrable (hj : Admissible N P α j) (T : ℝ) :
    Integrable (fun p : Ω × Jump d => V.gain α T j p.2 (N p.1)) (P.prod (intensity d α)) :=
  ((V.apply_admissible hj T).intensity_integrable).sub
    (V.linear_admissible hj T).intensity_integrable

end Smooth
end NonlinearEW.Compensator
