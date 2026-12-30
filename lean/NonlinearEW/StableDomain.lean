import NonlinearEW.StableTriplet

/-! The predictable stable integral has the pathwise Lᵅ domain. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {α : ℝ}

theorem small_mass (ha : 1 < α) (hb : α < 2) (h : ℝ) :
    (∫⁻ z, ‖χ (h*z)‖ₑ ^ (2:ℝ) ∂levyMeasure α) ≤ smallConstant α * ‖h‖ₑ ^ α := by
  have ha0 := zero_lt_one.trans ha
  by_cases hh : h = 0
  · simp [hh,χ]
  have hu := abs_pos.mpr hh
  have h₁ := lintegral_weight_rpow_le (b:=|h|⁻¹) (a:=0) ha0.le hu.le le_rfl hb
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h₁.trans_eq ?_)
  · filter_upwards [positive_marks α] with z hz
    simp only [χ,abs_mul, abs_of_pos hz, ← not_lt, ← inv_lt_iff_one_lt_mul₀' hu,
      weight]
    rcases le_or_gt z |h|⁻¹ with hl|hl
    · rw [ite_eq_left (not_lt.mpr hl),indicator_of_mem (show z ∈ Ioc (0:ℝ) |h|⁻¹ from
        ⟨hz,hl⟩),Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos hz]
    · rw [ite_eq_right (not_not.mpr hl),indicator_of_notMem
        (show z ∉ Ioc (0:ℝ) |h|⁻¹ from fun h => (not_lt.mpr h.2) hl),eNorm_zero]
  · rw [smallConstant,Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg hu.le ha0.le,
      ← ENNReal.ofReal_mul (div_nonneg ha0.le (sub_nonneg.mpr hb.le)),← scale hu 2 α]
    congr 1
    ring

theorem capped_mass (ha : 1 < α) (hb : α < 2) (h : ℝ) :
    scaledMoment (levyMeasure α) 2 h ≤ (smallConstant α + bigConstant α) * ‖h‖ₑ ^ α := by
  rw [add_mul,← large_mass ha]
  refine le_trans ?_ (add_le_add (small_mass ha hb h) le_rfl)
  rw [← lintegral_add_left
    (show Measurable (fun z : ℝ => ‖χ (h*z)‖ₑ ^ (2:ℝ)) from
      (measurable_χ.comp (measurable_const.mul measurable_id)).eNorm.pow_const (2:ℝ))]
  apply lintegral_mono
  intro z
  dsimp only
  rcases le_or_gt |h*z| 1 with hz|hz
  · rw [χ, ite_eq_left hz]
    exact (ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      le_self_add
  · have he : large h z = h*z := by
      simp only [large,LevyIntegration.above,Nat.cast_zero,zero_add,div_one,ite_eq_left hz]
    rw [he]
    refine (ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [ENNReal.one_rpow]
    exact (show (1:ℝ≥0∞) ≤ ‖h*z‖ₑ by
      simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hz.le).trans le_add_self

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete]
  {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity d α))
  (ha : 1 < α) (hb : α < 2)
  {H : Field d Ω}

def energy (α : ℝ) (H : Field d Ω) (ω : Ω) :=
  ∫⁻ y, ‖H (y,ω)‖ₑ ^ α ∂base d

theorem admissible_iff (H : Field d Ω) :
    (basis hN ha hb).admissible H ↔ ∀ᵐ ω ∂P, energy α H ω ≠ ∞ := by
  apply eventually_congr
  filter_upwards with ω
  have hc : bigConstant α ≠ ∞ := ENNReal.ofReal_ne_top
  have hn : bigConstant α ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos (zero_lt_one.trans ha) (sub_pos.mpr ha))).ne'
  constructor
  · intro hf
    have he : bigConstant α * energy α H ω ≠ ∞ := by
      refine ne_top_of_le_ne_top hf ?_
      rw [energy,← lintegral_const_mul' _ _ hc]
      apply lintegral_mono
      intro y
      dsimp only
      rw [Noise.characteristic,drift_mass]
      exact le_self_add
    exact fun h => he (by rw [h,ENNReal.mul_top hn])
  · intro he
    have hconst : bigConstant α + (smallConstant α + bigConstant α) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hc, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hc⟩⟩
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hconst he) ?_
    rw [energy,← lintegral_const_mul' _ _ hconst]
    apply lintegral_mono
    intro y
    dsimp only
    rw [Noise.characteristic,drift_mass,add_mul]
    exact add_le_add le_rfl (capped_mass ha hb _)

theorem daniell_stable (hp : (basis hN ha hb).Predictable H) :
    (basis hN ha hb).DaniellIntegrable H ↔ ∀ᵐ ω ∂P, energy α H ω ≠ ∞ :=
  (Noise.daniell_integrable_iff hp).trans (admissible_iff hN ha hb H)

end NonlinearEW.Transport
