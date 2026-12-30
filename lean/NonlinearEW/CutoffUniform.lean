import NonlinearEW.CutoffBand

/-!
# Lower and upper cutoff removal in uniform norms

The supremum is over deterministic points, outside the probability norm.
A single field works on all finite horizons. The comparison to the full
solution keeps the actual observation time in the large-mark coefficient.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

/-- Supremum of the probability norms over `(0,T] × ℝ²`. -/
def slabNorm (P : Measure Ω) (p : ℝ≥0∞) (T : ℝ) (F : SpaceTime 2 → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ q : {q : SpaceTime 2 // q.1 ∈ Ioc 0 T}, eLpNorm (F q.val) p P

namespace Cutoff

lemma error_zero {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun b : ℝ => ENNReal.ofReal (C * b^δ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [Real.zero_rpow hδ.ne',mul_zero,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal ((h.rpow_const (Or.inr hδ.le)).const_mul C)

omit [IsProbabilityMeasure P] in
lemma triangle (F G H : Ω → ℝ) :
    eLpNorm (F-H) 1 P ≤ eLpNorm (F-G) 1 P + eLpNorm (G-H) 1 P := by
  simpa only [sub_add_sub_cancel] using
    (eLpNorm_add_le (f:=F-G) (g:=G-H) (μ:=P) (le_refl 1))

lemma one_le (hp : 1 < p) : 1 ≤ ENNReal.ofReal p := by
  simpa using ENNReal.ofReal_le_ofReal hp.le

def tail (m : Profile) (α β L T : ℝ) :=
  2 * ENNReal.ofReal (massTop α β L * T) * ENNReal.ofReal m.size

lemma tail_mono (m : Profile) (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    2 * ENNReal.ofReal (massTop α β L * q.1) * m.val q ≤ tail m α β L T :=
  mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ht (massTop_nonneg hα hβ hL)))) (m.bound q hq)

lemma tail_zero (m : Profile) (hα : 1 < α) (β T : ℝ) :
    Tendsto (fun L => tail m α β L T) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hα)
  rw [neg_sub] at h
  have h' := ENNReal.tendsto_ofReal ((h.const_mul (α * β / (α - 1))).mul_const T)
  simp only [mul_zero,zero_mul,ENNReal.ofReal_zero] at h'
  have h'' := ENNReal.Tendsto.const_mul h' (a:=2) (Or.inr ENNReal.ofNat_ne_top)
  simpa only [tail,massTop,mul_zero,zero_mul] using ENNReal.Tendsto.mul_const h''
    (b:=ENNReal.ofReal m.size) (Or.inr ENNReal.ofReal_ne_top)

end Cutoff

namespace Profile

open Cutoff
variable (m : Profile)

theorem bandAt_memLp (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    MemLp (m.bandAt N α β b L q) (ENNReal.ofReal p) P :=
  (m.bandAt_bound hN hα hβ hb hbL hp hp2 q hq).trans_lt ENNReal.ofReal_lt_top

theorem bandLimit_memLp (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    MemLp (m.bandLimit N α β L q) (ENNReal.ofReal p) P :=
  (m.bandLimit_bound hN hα hβ hL hp hp2 q hq).trans_lt ENNReal.ofReal_lt_top

theorem bandLimit_uniform_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hp : α < p) (hp2 : p < 2) (T : ℝ) :
    slabNorm P (ENNReal.ofReal p) T (m.bandLimit N α β L) ≤
      ENNReal.ofReal (Cutoff.bound m α β L p T) := by
  refine iSup_le fun q => ?_
  exact (m.bandLimit_bound hN hα hβ hL hp hp2 q.val q.property.1.le).trans
    (ENNReal.ofReal_le_ofReal (bound_mono m hα hβ hL.le hp hp2 q.property.2))

theorem band_uniform_error (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (T : ℝ) :
    slabNorm P (ENNReal.ofReal p) T (m.bandAt N α β b L - m.bandLimit N α β L) ≤
      ENNReal.ofReal (Cutoff.bound m α β L p T * b^((p-α)/p)) := by
  refine iSup_le fun q => ?_
  exact (m.band_error hN hα hβ hb hbL hp hp2 q.val q.property.1.le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (bound_mono m hα hβ (hb.le.trans hbL) hp hp2 q.property.2) (Real.rpow_nonneg hb.le _)))

/-- Uniform Lᵖ convergence for all lower cutoffs b ↓ 0. -/
theorem band_uniform (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hp : α < p) (hp2 : p < 2) (T : ℝ) :
    Tendsto (fun b => slabNorm P (ENNReal.ofReal p) T
      (m.bandAt N α β b L - m.bandLimit N α β L)) (𝓝[>] 0) (𝓝 0) := by
  have h := error_zero (div_pos (sub_pos.mpr hp) (zero_lt_one.trans (hα.trans hp)))
    (Cutoff.bound m α β L p T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with b hb
  exact m.band_uniform_error hN hα hβ hb.1 hb.2 hp hp2 T

theorem band_l1 (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hp : α < p) (hp2 : p < 2)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    Tendsto (fun b => eLpNorm (m.bandAt N α β b L q - m.bandLimit N α β L q) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
  have h := error_zero (div_pos (sub_pos.mpr hp) (zero_lt_one.trans (hα.trans hp)))
    (Cutoff.bound m α β L p q.1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with b hb
  exact (eLpNorm_le_eLpNorm_of_exponent_le (Cutoff.one_le (hα.trans hp))).trans
    (m.band_error hN hα hβ hb.1 hb.2 hp hp2 q hq)

theorem bandAt_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    ∫ ω, m.bandAt N α β b L q ω ∂P = m.real q := by
  have hmeas := (measurable_sol_kernel heat (weight β b L) 0 m.val measurable_heat
    (measurable_weight β b L) m.heatFlow.measurable (mass α β b L) N).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  have hm : Measurable (fun ω => sol heat (weight β b L) 0 m.val (mass α β b L) (N ω) q) := hmeas
  have h := lintegral_sol heat _ 0 _ hN isTransitionDensity_heat (measurable_weight β b L)
    m.heatFlow (mass_nonneg hα hβ hb hbL) (lintegral_weight hα hβ hb hbL) q hq
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm (h.trans_ne (m.finite q hq)))).trans
    (congrArg ENNReal.toReal h)

theorem bandLimit_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    ∫ ω, m.bandLimit N α β L q ω ∂P = m.real q := by
  have hi : ∀ᶠ b in 𝓝[>] (0:ℝ), Integrable (m.bandAt N α β b L q) P := by
    filter_upwards [Ioc_mem_nhdsGT hL] with b hb
    exact (m.bandAt_memLp hN hα hβ hb.1 hb.2 hp hp2 q hq).integrable
      (Cutoff.one_le (hα.trans hp))
  have hv := m.band_l1 hN hα hβ hL hp hp2 q hq
  have hl := tendsto_integral_of_L1 _ (m.bandLimit_at q).aestronglyMeasurable hi
    (hv.congr fun b => eLpNorm_one_eq_lintegral_eNorm
      (((m.bandAt_at q).sub (m.bandLimit_at q)).aestronglyMeasurable))
  apply tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hL] with b hb
  exact (m.bandAt_mean hN hα hβ hb.1 hb.2 q hq).symm

/-- The real series with no upper mark cutoff. -/
def topAt (N : Kernel Ω (Atom (Space 2))) (α β b : ℝ) (q : SpaceTime 2) (ω : Ω) : ℝ :=
  (m.top α β b (N ω) q).toReal

omit [IsSFiniteKernel N] in
theorem full_nonneg (q : SpaceTime 2) (ω : Ω) : 0 ≤ m.full N α β q ω := by
  rw [full,liminf_eq]
  let S := {a : ℝ | ∀ᶠ n in atTop, a ≤ m.step N α β q n ω}
  by_cases h : BddAbove S
  · exact le_csSup h (show (0:ℝ) ∈ S from Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  · exact (Real.sSup_of_not_bddAbove h).symm.le

theorem topAt_bandAt (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    eLpNorm (m.topAt N α β b q - m.bandAt N α β b L q) 1 P ≤
      2 * ENNReal.ofReal (massTop α β L * q.1) * m.val q := by
  have hm : Measurable (m.topAt N α β b q) := (m.top_at q).ennreal_toReal
  rw [eLpNorm_one_eq_lintegral_eNorm ((hm.sub (m.bandAt_at q)).aestronglyMeasurable)]
  exact remove_high m hN hα hβ hb hbL q hq

/-- The comparison survives removal of the lower cutoff with no loss
in the large-mark constant. -/
theorem large (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (h2 : α < 2)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    eLpNorm (m.full N α β q - m.bandLimit N α β L q) 1 P ≤
      2 * ENNReal.ofReal (massTop α β L * q.1) * m.val q := by
  let X := m.full N α β q
  let Y := m.bandLimit N α β L q
  let C := 2 * ENNReal.ofReal (massTop α β L * q.1) * m.val q
  have ht : Tendsto (fun n => eLpNorm (m.topAt N α β (invLevel n) q - X) 1 P)
      atTop (𝓝 0) := by
    refine (m.full_l1 hN hα h2 hβ hq).congr fun n => ?_
    have hm : Measurable (m.topAt N α β (invLevel n) q) := (m.top_at q).ennreal_toReal
    exact (eLpNorm_one_eq_lintegral_eNorm (hm.sub (m.full_at q)).aestronglyMeasurable).symm
  have hv := m.band_l1 hN hα hβ hL (p:=(α+2)/2) (by linarith) (by linarith) q hq
  have hv' := hv.comp (show Tendsto invLevel atTop (𝓝[>] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel, Eventually.of_forall invLevel_pos⟩)
  have h := ht.add (hv'.const_add C)
  rw [add_zero,zero_add] at h
  apply ge_of_tendsto h
  filter_upwards [tendsto_invLevel.eventually_lt_const hL] with n hn
  let A := m.topAt N α β (invLevel n) q
  let B := m.bandAt N α β (invLevel n) L q
  have he := m.topAt_bandAt hN hα hβ (invLevel_pos n) hn.le q hq
  exact (triangle X A Y).trans (add_le_add (eLpNorm_sub_comm X A 1 P).le
    ((triangle A B Y).trans (add_le_add he le_rfl)))

/-- Uniform first-moment error, with a free upper mark L. -/
theorem top_uniform_error (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (T : ℝ) :
    slabNorm P 1 T (m.topAt N α β b - m.full N α β) ≤
      tail m α β L T + tail m α β L T +
        ENNReal.ofReal (Cutoff.bound m α β L p T * b^((p-α)/p)) := by
  have hL := hb.trans_le hbL
  refine iSup_le fun q => ?_
  have hq := q.property.1.le
  have ht := q.property.2
  have h₁ := (m.topAt_bandAt hN hα hβ hb hbL q.val hq).trans (tail_mono m hα hβ hL q.val hq ht)
  have h₂ := (m.large hN hα hβ hL (hp.trans hp2) q.val hq).trans (tail_mono m hα hβ hL q.val hq ht)
  have h₃ := (eLpNorm_le_eLpNorm_of_exponent_le (Cutoff.one_le (hα.trans hp))).trans
    ((m.band_error hN hα hβ hb hbL hp hp2 q.val hq).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (bound_mono m hα hβ hL.le hp hp2 ht) (Real.rpow_nonneg hb.le _))))
  let X := m.topAt N α β b q.val
  let A := m.bandAt N α β b L q.val
  let B := m.bandLimit N α β L q.val
  let Y := m.full N α β q.val
  rw [eLpNorm_sub_comm] at h₂
  rw [add_assoc,add_comm (tail m α β L T) (ENNReal.ofReal _)]
  exact (triangle X A Y).trans (add_le_add h₁ ((triangle A B Y).trans (add_le_add h₃ h₂)))

/-- Uniform L¹ convergence with no upper cutoff, for arbitrary b ↓ 0. -/
theorem top_uniform (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (h2 : α < 2) (T : ℝ) :
    Tendsto (fun b => slabNorm P 1 T (m.topAt N α β b - m.full N α β))
      (𝓝[>] 0) (𝓝 0) := by
  let p := (α+2)/2
  have hp : α < p := by unfold p; linarith
  have hp2 : p < 2 := by unfold p; linarith
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have h := tail_zero m hα β T
  have ht := h.add h
  rw [zero_add] at ht
  obtain ⟨L,hL,hεL⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const hε)).exists
  have hb := (error_zero (div_pos (sub_pos.mpr hp) (zero_lt_one.trans (hα.trans hp)))
    (Cutoff.bound m α β L p T)).const_add (tail m α β L T + tail m α β L T)
  rw [add_zero] at hb
  filter_upwards [Ioc_mem_nhdsGT hL,hb.eventually_lt_const hεL] with b hbb he
  exact (m.top_uniform_error hN hα hβ hbb.1 hbb.2 hp hp2 T).trans he.le

end Profile
end NonlinearEW.White
