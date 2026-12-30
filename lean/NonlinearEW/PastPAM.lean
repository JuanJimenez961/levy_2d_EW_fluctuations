import NonlinearEW.PastHeat

/-! The tested finite-cutoff PAM as a compensated sum. We use a strict
time inequality in the past variable. This produces a pathwise identity
for the stopped kernel, including the integrating atom's own time. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe)

def flowJump (D : Flat.Probe) (α β a : ℝ) : Input 2 :=
  fun z m => (fluctScale α β)⁻¹ * testedLink (weightTop β a) D.h D.t (pre α β a) z m

theorem flowJump_meas (α β a : ℝ) : Measurable (uncurry (flowJump D α β a)) :=
  measurable_const.mul (tested_meas (measurable_weightTop β a) D.measurable
    (pre_meas α β a) D.t)

theorem ready (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) : Admissible N P α (flowJump D α β a) := by
  refine ⟨flowJump_meas D α β a,?_,?_,?_⟩
  · intro z v m h
    unfold flowJump
    rw [tested_pred _ _ _ (pre_pred α β a) z v m h]
  · intro z m h
    simp [flowJump,testedLink,not_lt.mpr h]
  · have hc := (lintegral_weightTop hα hβ ha).trans_ne ENNReal.ofReal_ne_top
    have hi := tested_int (measurable_weightTop β a) hc D.measurable D.integrable D.bounded
      (pre_meas α β a) (T:=D.t) (N:=N) (P:=P) (B:=1) (by norm_num)
        (fun r hr _ => pre_mean hN hα hβ ha r hr)
    simp only [flowJump,eNorm_mul,lintegral_const_mul' _ _ (show ‖(fluctScale α β)⁻¹‖ₑ ≠ ∞ from eNorm_ne_top)]
    exact ENNReal.mul_ne_top (show ‖(fluctScale α β)⁻¹‖ₑ ≠ ∞ from eNorm_ne_top) hi

def value (D : Flat.Probe) (α β a : ℝ) (m : Compensator.Env 2) :=
  (∫ x, D.h x * ((Profile.flat.top α β a m (D.t,x)).toReal - 1)) / fluctScale α β

lemma earlier_eq (hs : s ∈ Ioo 0 D.t) (hn : ∀ x, 0 ≤ D.h x)
    (α β a : ℝ) (z : Jump 2) (m : Compensator.Env 2) :
    (Prod.fst ⁻¹' Iio s).indicator (fun y : Jump 2 => flowJump D α β a y m) z =
      (fluctScale α β)⁻¹ * testedLink (weightTop β a) (evolve D.h (D.t-s)) s
        (pre α β a) z m := by
  by_cases h : z.1 < s
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Iio s from h)]
    simp only [flowJump,testedLink,h,h.trans hs.2,and_true]
    split
    · rw [evolve_add D.measurable hn D.bounded (sub_pos.mpr h) (sub_pos.mpr hs.2),
        show s - z.1 + (D.t - s) = D.t - z.1 by ring]
    · rfl
  simp [indicator,mem_preimage,mem_Iio,h,testedLink]

lemma terminal_eq (α β a : ℝ) (z : Jump 2) (m : Compensator.Env 2) :
    (Prod.fst ⁻¹' Iio D.t).indicator (fun y : Jump 2 => flowJump D α β a y m) z =
      (fluctScale α β)⁻¹ * testedLink (weightTop β a) D.h D.t (pre α β a) z m := by
  by_cases h : z.1 < D.t <;> simp [indicator,mem_preimage,mem_Iio,h,flowJump,testedLink]

def earlier (s : ℝ) (hs : s ∈ Ioo 0 D.t) : Flat.Probe where
  t := s
  ht := hs.1
  h := evolve D.h (D.t-s)
  measurable := evolve_meas D.measurable _
  integrable := (evolve_contraction D.measurable D.integrable (sub_pos.mpr hs.2)).1
  bound := D.bound
  bounded := evolve_bound D.measurable D.bounded (sub_pos.mpr hs.2)

lemma pre_eval {B : Flat.Probe}
    (he : ∀ (z : Jump 2) (m : Compensator.Env 2),
      (Prod.fst ⁻¹' Iio B.t).indicator (fun y : Jump 2 => flowJump D α β a y m) z =
       (fluctScale α β)⁻¹ * testedLink (weightTop β a) B.h B.t (pre α β a) z m)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) :
    (fun ω => before α (flowJump D α β a) B.t (N ω)) =ᵐ[P] fun ω => value B α β a (N ω) := by
  filter_upwards [ae_finitize_eq hN, top_fubini hN hα hβ ha B.ht B.measurable B.integrable
    B.bounded] with ω hf heq
  have he' := funext fun z => he z (N ω)
  rw [value,heq,compInt,div_eq_inv_mul,before,timePrelimit,timePrelimit,hf,
    ← integral_indicator (measurable_fst measurableSet_Iio),
    ← integral_indicator (measurable_fst measurableSet_Iio),he',integral_const_mul,
    integral_const_mul,mul_sub]

lemma terminal (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) :
    (fun ω => current α (flowJump D α β a) D.t (N ω)) =ᵐ[P] fun ω => value D α β a (N ω) :=
  Filter.EventuallyEq.trans ((ready D hN hα hβ ha).fixed_time hN D.t)
    (pre_eval D (B:=D) (terminal_eq D α β a) hN hα hβ ha)

end NonlinearEW.Compensator
