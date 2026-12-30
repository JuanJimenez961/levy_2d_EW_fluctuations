import NonlinearEW.SharpSecondThinBox
import NonlinearEW.SharpSecondSections

/-!
# Uniform square-function estimates on both sides of the witness
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)
namespace Thin

variable {d r : ℝ}

def volumeCost (r : ℝ) := (volume (region D r)).toReal

lemma w_cost (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (r : ℝ) :
    (∫⁻ z, ENNReal.ofReal (w D α a r z)^2 ∂intensity 2 α) ≤
      ENNReal.ofReal (volumeCost D r) := by
  have hm := mark_power hα h₂ ha (M:=1) zero_le_one
    (show level α ≤ 1 * Stein.cutoff α by simpa using level_le hα h₂) h₂
  have ht := hm.lintegral (by norm_num)
  rw [div_self (sub_pos.mpr h₂).ne',Real.one_rpow,one_mul,ENNReal.ofReal_one] at ht
  simp_rw [ENNReal.rpow_two,Real.eNorm_eq_ofReal (mark_nn hα h₂ ha _ _)] at ht
  let e : SpaceTime 2 × ℝ ≃ᵐ Z := MeasurableEquiv.prodAssoc
  have hs : MeasurePreserving e (volume.prod (levyMeasure α)) (intensity 2 α) :=
    measurePreserving_prodAssoc _ _ _
  have hw : Measurable (fun z => ENNReal.ofReal (w D α a r z)^2) :=
    ((w_meas D α a r).ennreal_ofReal.pow_const _)
  rw [←hs.lintegral_comp hw,lintegral_prod (fun z => ENNReal.ofReal (w D α a r (e z))^2) (hw.comp e.measurable).aemeasurable]
  let U := (region D r).indicator (fun _ => (1 : ℝ≥0∞))
  refine le_trans (b:=(∫⁻ v, U v)) (lintegral_mono ?_) ?_
  · intro v
    have ee : ∀ y, e (v,y) = (v.1,v.2,y) := fun _ => rfl
    by_cases hv : v ∈ region D r
    · simp [U,hv,w,ee,ht]
    · simp [U,hv,w,ee]
  · simp [U,lintegral_indicator (region_meas D r),volumeCost,
      ENNReal.ofReal_toReal (region_finite D r)]

lemma section_power {x v m : ℝ} (hx : |x| ≤ (1+D.bound) * m) (hm : 0 ≤ m)
    (hv : |x| ≤ |v|) (hp : 1 < p) (hp' : p < 2) :
    ‖x‖ₑ^2 ≤ ENNReal.ofReal ((1+D.bound) * m^(2-p)) * ‖v‖ₑ^p := by
  have hD : 1 ≤ 1+D.bound := le_add_of_nonneg_right (bound_nn D)
  have hD' := zero_le_one.trans hD
  have hq := (sub_pos.mpr hp').le
  have hp₀ := (zero_lt_one.trans hp).le
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : |x| ^ 2 = |x| ^ (2-p) * |x| ^ p := by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hq hp₀,sub_add_cancel,Real.rpow_two]
  rw [he]
  refine mul_le_mul ?_ (Real.rpow_le_rpow (abs_nonneg _) hv hp₀) (by positivity) (by positivity)
  refine (Real.rpow_le_rpow (abs_nonneg _) hx hq).trans ?_
  rw [Real.mul_rpow hD' hm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hD (by linarith)) (by positivity)

def rowCost (C : ℝ) := (1+D.bound)^3 * C

lemma rowCost_nn (hC : 0 ≤ C) : 0 ≤ rowCost D C := by
  have := bound_nn D
  unfold rowCost
  positivity



variable {G : ℝ}

lemma section_budget {z : Z} {f k : Z → ℝ} (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hmax : b ≤ cutHeight β)
    (hs : fluctScale α β ≤ 1) (hc : cost α β (mid α) D.t ≤ C*G)
    (hk : Side D α β a b z k) (hm : ∀ y, f y ≠ 0 → w D α a r z = mark α a b z.2.2)
    (hf : ∀ y, f y = 0 ∨ f y = k y)
    (hu : ∀ y, |f y| ≤ D.bound * fluctScale α β * w D α a r z) :
    (∫⁻ y, ‖f y‖ₑ^2 ∂intensity 2 α) ≤ ENNReal.ofReal (rowCost D C * G) *
        ENNReal.ofReal (w D α a r z)^2 := by
  by_cases h : ∀ y, f y = 0
  · simp [h]
  push Not at h
  obtain ⟨y,hy⟩ := h
  have he := hm y hy
  have hw := w_nn D hα h₂ ha.le r z
  have hd := bound_nn D
  have hn : 0 ≤ 1 + D.bound := by positivity
  have hp := hα.trans (mid_left h₂)
  have hp' := mid_right h₂
  let Q := (1+D.bound) * w D α a r z ^ (2-mid α)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hr := hk.budget hα h₂ hβ.le ha hab hmax (mid_left h₂) hp'
  rw [←he] at hr
  have hr' := (le_mul_of_one_le_left' (show (1:ℝ≥0∞) ≤ 4 by norm_num)).trans hr
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal Q * ‖k y‖ₑ ^ mid α ∂intensity 2 α := by
      refine lintegral_mono fun x => section_power D ((hu x).trans ?_) hw ?_ hp hp'
      · exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right hd hs).trans (le_add_of_nonneg_left zero_le_one)) hw
      · rcases hf x with hz | hz <;> simp [hz]
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hr' _).trans ?_
      rw [← ENNReal.ofReal_mul hQ,← ENNReal.ofReal_pow hw,← ENNReal.ofReal_mul'
        (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have he' : w D α a r z ^ (2-mid α) * w D α a r z ^ mid α = w D α a r z ^ 2 := by
        rw [← Real.rpow_add_of_nonneg hw (sub_pos.mpr hp').le (zero_lt_one.trans hp).le,
          sub_add_cancel,Real.rpow_two]
      unfold Q rowCost
      calc
        _ = (1+D.bound)^3 * cost α β (mid α) D.t * w D α a r z ^ 2 := by
          rw [←he']; ring
        _ ≤ _ := by
          rw [mul_assoc ((1+D.bound)^3) C G]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)



lemma row_estimates (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) (hmax : b ≤ cutHeight β)
    (hs : fluctScale α β ≤ 1) (hc : cost α β (mid α) D.t ≤ C*G)
    (hd : 0 < d) (hb : level α ≤ b) (r : ℝ) (z : Z) :
    (∫⁻ y, ‖L D α β a b d r z y‖ₑ^2 ∂intensity 2 α) ≤ ENNReal.ofReal (rowCost D C * G) *
        ENNReal.ofReal (w D α a r z)^2 ∧
    (∫⁻ y, ‖L D α β a b d r y z‖ₑ^2 ∂intensity 2 α) ≤ ENNReal.ofReal (rowCost D C * G) *
        ENNReal.ofReal (w D α a r z)^2 :=
  ⟨section_budget D hα h₂ hβ ha hab hmax hs hc (row_side D hα h₂ ha.le β b z)
    (fun _ h => (w_eq D hd hb (L_mask D h)).1) (L_cut D α β a b d r z)
    (fun y => (L_bound D hα h₂ hβ ha.le hd hb z y).1),
   section_budget D hα h₂ hβ ha hab hmax hs hc (col_side D hα h₂ hβ ha.le b z)
    (fun _ h => (w_eq D hd hb (L_mask D h)).2) (fun y => L_cut D α β a b d r y z)
    (fun y => (L_bound D hα h₂ hβ ha.le hd hb y z).2)⟩

lemma row_integrals {f : Z → ℝ≥0∞} (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hf : ∀ z, f z ≤ ENNReal.ofReal C * ENNReal.ofReal (w D α a r z)^2) :
    (∫⁻ z, f z ∂intensity 2 α) ≤ ENNReal.ofReal C * ENNReal.ofReal (volumeCost D r) ∧
    (∫⁻ z, f z^2 ∂intensity 2 α) ≤ ENNReal.ofReal C ^ 2 * ENNReal.ofReal (volumeCost D r) := by
  have ht : (∫⁻ z, f z ∂intensity 2 α) ≤ ENNReal.ofReal C *
      ENNReal.ofReal (volumeCost D r) := by
    refine (lintegral_mono hf).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (w_cost D hα h₂ ha r) _
  refine ⟨ht,?_⟩
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * f z ∂intensity 2 α := by
      apply lintegral_mono
      intro z
      have hw : ENNReal.ofReal (w D α a r z) ≤ 1 := ENNReal.ofReal_le_one.mpr
        ((w_le D hα h₂ a r z).trans (gap_le_one h₂))
      dsimp only
      rw [sq]
      exact mul_le_mul_left ((hf z).trans (mul_le_of_le_one_right' (pow_le_one₀
        zero_le hw))) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,sq,mul_assoc]
      exact mul_le_mul_right ht _


end Thin

end NonlinearEW.Sharp
