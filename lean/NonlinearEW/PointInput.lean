import NonlinearEW.PointKernel

/-! A compensated heat convolution stopped at an intermediate time. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}


def jump (α β a t : ℝ) (x : Space 2) : Input 2 :=
  fieldLink (weightTop β a) 0 (t,x) (pre α β a)

def field (α β a t : ℝ) (x : Space 2) (m : Compensator.Env 2) (q : SpaceTime 2) :=
  density (t-q.1) x q.2 * pre α β a q m

lemma earlier_eq (hs : s ∈ Ioo 0 t) (x : Space 2)
    (α β a : ℝ) (z : Jump 2) (m : Compensator.Env 2) :
    (Prod.fst ⁻¹' Iio s).indicator (fun y : Jump 2 => jump α β a t x y m) z =
      testedLink (weightTop β a) (density (t-s) x) s (pre α β a) z m := by
  by_cases h : z.1 < s
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Iio s from h)]
    simp only [jump,fieldLink,link,testedLink,h,h.trans hs.2,and_true]
    split
    · rw [evolve_density (sub_pos.mpr hs.2) (sub_pos.mpr h),
        show s-z.1+(t-s) = t-z.1 by ring, ENNReal.toReal_mul,density]
    · simp
  simp [indicator,mem_preimage,mem_Iio,h,testedLink]

lemma terminal_eq (α β a t : ℝ) (x : Space 2) :
    stopAt t (jump α β a t x) = jump α β a t x := by
  funext z m
  by_cases h : z.1 ≤ t
  · simp [stopAt,h]
  simp [stopAt,h,jump,fieldLink,link,not_lt.mpr (le_of_not_ge h)]

variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (hβ : 0 ≤ β)
include hN hα hβ

theorem admissible (ha : 0 < a) (ht : 0 < t) (x : Space 2) :
    Admissible N P α (jump α β a t x) := by
  refine ⟨measurable_fieldLink (measurable_weightTop _ _) _ _ (pre_meas _ _ _),
    isPredictableFun_fieldLink _ _ _ (pre_pred α β a),?_,?_⟩
  · intro z m hz
    simp [jump,fieldLink,link,not_lt.mpr hz]
  exact lintegral_fieldLink_profile_ne_top hN (measurable_weightTop _ _) Profile.flat.heatFlow
    (massTop_nonneg hα hβ ha) (lintegral_weightTop hα hβ ha)
    (t,x) (Profile.flat.finite _ ht.le)

theorem terminal (ha : 0 < a) (ht : 0 < t) (x : Space 2) :
    (fun ω => current α (jump α β a t x) t (N ω)) =ᵐ[P] fun ω =>
      (Profile.flat.top α β a (N ω) (t,x)).toReal - 1 := by
  apply EventuallyEq.trans (current_eq hN _ t)
  rw [terminal_eq]
  have h := ae_compInt_profile hN (measurable_weightTop β a) Profile.flat.heatFlow
    (massTop_nonneg hα hβ ha) (lintegral_weightTop hα hβ ha)
    (t,x) ht.le (Profile.flat.finite _ ht.le)
  rwa [show (Profile.flat.val (t,x)).toReal = 1 from ENNReal.toReal_one] at h

theorem intermediate (ha : 0 < a) (hs : s ∈ Ioo 0 t) (x : Space 2) :
    (fun ω => before α (jump α β a t x) s (N ω)) =ᵐ[P] fun ω =>
      ∫ y, density (t-s) x y * ((Profile.flat.top α β a (N ω) (s,y)).toReal - 1) := by
  filter_upwards [ae_finitize_eq hN, top_fubini hN hα hβ ha hs.1 (measurable_density_at (t-s) x)
    (int_density (sub_pos.mpr hs.2) x) (density_bound (sub_pos.mpr hs.2) x)] with ω hf he
  rw [he,before,compInt,timePrelimit,timePrelimit,hf,
    ← integral_indicator (measurable_fst measurableSet_Iio),
    ← integral_indicator (measurable_fst measurableSet_Iio),
    funext fun z => earlier_eq hs x α β a z (N ω)]

end Point
end NonlinearEW.Compensator
