import NonlinearEW.CutoffClock

/-!
# Weighted norm and the energy of a predictable integrand

The norm uses the weight exp(-r t) before taking the supremum. The
p-energy bound also applies to the entire interval of marks (0,L].
Only the first-moment estimate needs a strictly positive lower cutoff.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff

abbrev Input := SpaceTime 2 → Env → ℝ

/-- Configuration measurability and invariance under adding a future atom. -/
structure Causal (F : Input) : Prop where
  meas : Measurable (uncurry F)
  past : ∀ (u : SpaceTime 2) (z : Atom (Space 2)) n, u.1 ≤ z.1 →
    F u (n + Measure.dirac z) = F u n

/-- Evaluation of a field on the given noise. -/
def sample (N : Kernel Ω (Atom (Space 2))) (F : Input) (q : SpaceTime 2) (ω : Ω) :=
  F q (N ω)

def weighted (N : Kernel Ω (Atom (Space 2))) (P : Measure Ω) (p r T : ℝ) (F : Input) : ℝ≥0∞ :=
  ⨆ q : {q : SpaceTime 2 // q.1 ∈ Ioc 0 T},
    factor (-r) q.val.1 * eLpNorm (sample N F q.val) (ENNReal.ofReal p) P

variable {F G : Input} {r : ℝ}

lemma Causal.sub (hF : Causal F) (hG : Causal G) : Causal (F-G) :=
  ⟨hF.meas.sub hG.meas,fun q z n h => congrArg₂ (· - ·) (hF.past q z n h) (hG.past q z n h)⟩

lemma Causal.add (hF : Causal F) (hG : Causal G) : Causal (F+G) :=
  ⟨hF.meas.add hG.meas,fun q z n h => congrArg₂ (· + ·) (hF.past q z n h) (hG.past q z n h)⟩

lemma causal_one : Causal (1 : Input) := ⟨measurable_const,fun _ _ _ _ => rfl⟩
lemma causal_field (m : Profile) : Causal (field m α β b L) := ⟨field_meas m,field_past m⟩
lemma causal_limitField (m : Profile) : Causal (limitField m α β L) :=
  ⟨limitField_meas m,limitField_past m⟩

omit [IsSFiniteKernel N] in
lemma Causal.sample_meas (hF : Causal F) (q : SpaceTime 2) : Measurable (sample N F q) :=
  hF.meas.comp (measurable_const.prodMk N.measurable)

lemma Causal.pred (hF : Causal F) (q : SpaceTime 2) (β b L : ℝ) :
    IsPredictableFun (fieldLink (weight β b L) 0 q F) :=
  isPredictableFun_fieldLink _ _ _ hF.past

section Norm

omit [IsSFiniteKernel N] [IsProbabilityMeasure P]

lemma weighted_zero : weighted N P p 0 T F = slabNorm P (ENNReal.ofReal p) T (sample N F) := by
  simp [weighted,slabNorm,factor]

lemma weighted_point (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    factor (-r) q.1 * eLpNorm (sample N F q) (ENNReal.ofReal p) P ≤ weighted N P p r T F :=
  le_iSup (fun u : {u : SpaceTime 2 // u.1 ∈ Ioc 0 T} =>
    factor (-r) u.val.1 * eLpNorm (sample N F u.val) (ENNReal.ofReal p) P) ⟨q,hq,ht⟩

lemma point_bound (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    eLpNorm (sample N F q) (ENNReal.ofReal p) P ≤ factor r q.1 * weighted N P p r T F := by
  refine le_trans ?_ (mul_le_mul' le_rfl (weighted_point q hq ht))
  rw [← mul_assoc,factor_cancel,one_mul]

lemma weighted_le (hr : 0 ≤ r) :
    weighted N P p r T F ≤ slabNorm P (ENNReal.ofReal p) T (sample N F) := by
  refine iSup_le fun q => le_iSup_of_le q ?_
  exact mul_le_of_le_one_left' (factor_le_one hr q.property.1.le)

lemma slab_le (hr : 0 ≤ r) :
    slabNorm P (ENNReal.ofReal p) T (sample N F) ≤ factor r T * weighted N P p r T F := by
  refine iSup_le fun q => ?_
  exact (point_bound q.val q.property.1 q.property.2).trans
    (mul_le_mul' (factor_mono hr q.property.2) le_rfl)

lemma weighted_add (hp : 1 < p) :
    weighted N P p r T (F+G) ≤ weighted N P p r T F + weighted N P p r T G := by
  refine iSup_le fun q => ?_
  refine le_trans (mul_le_mul' le_rfl (eLpNorm_add_le
    (f:=sample N F q.val) (g:=sample N G q.val) (one_le hp))) ?_
  rw [mul_add]
  exact add_le_add (weighted_point _ q.property.1 q.property.2)
    (weighted_point _ q.property.1 q.property.2)

lemma weighted_sub (hp : 1 < p) :
    weighted N P p r T (F-G) ≤ weighted N P p r T F + weighted N P p r T G := by
  refine iSup_le fun q => ?_
  refine le_trans (mul_le_mul' le_rfl (eLpNorm_sub_le
    (f:=sample N F q.val) (g:=sample N G q.val) (one_le hp))) ?_
  rw [mul_add]
  exact add_le_add (weighted_point _ q.property.1 q.property.2)
    (weighted_point _ q.property.1 q.property.2)

lemma weighted_neg : weighted N P p r T (-F) = weighted N P p r T F := by
  unfold weighted
  apply iSup_congr
  intro q
  change factor (-r) _ * eLpNorm (-(sample N F q.val)) _ _ = _
  rw [eLpNorm_neg]

lemma moment_eq (hF : Causal F) (hp : 0 < p) (q : SpaceTime 2) :
    moment N P p F q = eLpNorm (sample N F q) (ENNReal.ofReal p) P ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (hF.sample_meas q).aestronglyMeasurable,ENNReal.toReal_ofReal hp.le,one_div,
    ENNReal.rpow_inv_rpow hp.ne']
  rfl

lemma moment_point (hF : Causal F) (hp : 0 < p)
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    moment N P p F q ≤ factor (p*r) q.1 * weighted N P p r T F ^ p := by
  rw [moment_eq hF hp q]
  refine (ENNReal.rpow_le_rpow (point_bound (r:=r) q hq ht) hp.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,factor_pow hp.le]

lemma weighted_power (hF : Causal F) (hp : 0 < p) :
    weighted N P p r T F ^ p =
      ⨆ q : {q : SpaceTime 2 // q.1 ∈ Ioc 0 T}, factor (-(p*r)) q.val.1 *
        moment N P p F q.val := by
  rw [weighted,ENNReal.iSup_rpow_of_pos hp]
  exact iSup_congr fun q => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,factor_pow hp.le,mul_neg,moment_eq hF hp]

end Norm

omit [IsSFiniteKernel N] in
lemma weighted_one (hp : 0 < p) (hr : 0 ≤ r) :
    weighted N P p r T 1 ≤ 1 := by
  refine iSup_le fun q => ?_
  change factor (-r) q.val.1 * eLpNorm (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal p) P ≤ 1
  rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    measure_univ,ENNReal.one_rpow,eNorm_one,mul_one,mul_one]
  exact factor_le_one hr q.property.1.le

omit [IsSFiniteKernel N] in
lemma weighted_first (hp : 1 < p) : weighted N P 1 r T F ≤ weighted N P p r T F := by
  refine iSup_le fun q => le_iSup_of_le q ?_
  rw [ENNReal.ofReal_one]
  exact mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le (one_le hp))

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma convolution_weighted (hF : Causal F) (hp : 0 < p) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) :
    convolution p (moment N P p F) q ≤
      clock p r T * factor (p*r) q.1 * weighted N P p r T F ^ p := by
  have hpow := ENNReal.rpow_ne_top_of_nonneg hp.le hf
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' (clock_mono p r ht) le_rfl) le_rfl)
  rw [← convolution_exp hp r q,convolution,convolution,← lintegral_mul_const' _ _ hpow]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [← lintegral_mul_const' _ _ hpow]
  exact lintegral_mono fun y => by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (moment_point hF hp (s,y) hs.1 (hs.2.le.trans ht))

omit [IsSFiniteKernel N] in
lemma energy_bound (hF : Causal F) (hp : 0 < p) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) :
    (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β b L) 0 q F z (N ω)‖ₑ^p ∂intensity 2 α ∂P) ≤
      (∫⁻ z, weight β b L z ^ p ∂levyMeasure α) *
        (clock p r T * factor (p*r) q.1 * weighted N P p r T F ^ p) :=
  (lintegral_fieldLink_le (measurable_weight _ _ _) 0 q hF.meas hp).trans
    (mul_le_mul' le_rfl (convolution_weighted hF hp hf q ht))

omit [IsSFiniteKernel N] in
lemma first_finite (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L) (hp : 1 < p)
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) :
    (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β b L) 0 q F z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ := by
  have h₁ := ne_top_of_le_ne_top hf (weighted_first hp)
  have h := energy_bound (α:=α) (β:=β) (b:=b) (L:=L) hF zero_lt_one h₁ q ht
  simp only [ENNReal.rpow_one,lintegral_weight hα hβ hb hbL] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (clock_finite zero_lt_one (by norm_num) hr hT) (factor_ne_top _ _)) h₁)) h

omit [IsSFiniteKernel N] in
lemma energy_finite (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) :
    (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β b L) 0 q F z (N ω)‖ₑ^p ∂intensity 2 α ∂P) ≠ ∞ := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  refine ne_top_of_le_ne_top ?_ (energy_bound hF hp0 hf q ht)
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ hb hp))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (clock_finite hp0 hp2 hr hT) (factor_ne_top _ _))
      (ENNReal.rpow_ne_top_of_nonneg hp0.le hf))

end Cutoff
end NonlinearEW.White
