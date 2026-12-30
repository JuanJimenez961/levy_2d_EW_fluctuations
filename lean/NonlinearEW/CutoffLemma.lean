import NonlinearEW.CutoffUniform
import StablePAM.Solution.PredictableField

/-!
# Lemma 2.1

The upper-band limit has a predictable representative built from the same
geometric levels. Restricting a configuration to the strict past preserves
all ordered chains. One event of probability one suffices for this change
of representative, simultaneously at all points.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff

/-- A configuration version of U_L for use inside stochastic convolutions. -/
def limitField (m : Profile) (α β L : ℝ) (q : SpaceTime 2) (n : Env) : ℝ :=
  max 0 (liminf (fun k => field m α β (level L k) L q n) atTop)

theorem limitField_meas (m : Profile) : Measurable (uncurry (limitField m α β L)) :=
  measurable_const.max (Measurable.liminf fun k =>
    field_meas m (α:=α) (β:=β) (b:=level L k) (L:=L))

theorem limitField_past (m : Profile) (q : SpaceTime 2) (z : Atom (Space 2)) (n : Env)
    (h : q.1 ≤ z.1) :
    limitField m α β L q (n + Measure.dirac z) = limitField m α β L q n := by
  simp only [limitField,field_past m q z n h]

omit [IsSFiniteKernel N] in
theorem limitField_eq (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ q, limitField m α β L q (N ω) = m.bandLimit N α β L q ω := by
  filter_upwards [ae_finitize_eq hN] with ω hw
  intro q
  simp only [limitField,field,profileVersion,hw,Profile.bandLimit,Profile.bandAt]

omit [IsSFiniteKernel N] in
theorem strict_meas {F : SpaceTime 2 → Env → ℝ} (hF : Measurable (uncurry F)) :
    Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance]
      (fun v : (ℝ≥0 × Ω) × Space 2 =>
        F (v.1.1,v.2) (strictPast v.1.1 (N v.1.2))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (positiveNoiseFiltration N).predictable
  have ht : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    apply measurable_of_Ioi
    intro b
    rw [show (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi b = Ioi b ×ˢ univ by ext z; simp]
    exact measurableSet_predictable_Ioi_prod (𝓕:=positiveNoiseFiltration N)
      (i:=b) MeasurableSet.univ
  have htx := ((NNReal.continuous_coe.measurable.comp ht).comp
    (measurable_fst : Measurable (Prod.fst : (ℝ≥0 × Ω) × Space 2 → _))).prodMk measurable_snd
  exact hF.comp (htx.prodMk ((measurable_strictPast N).comp measurable_fst))

omit [IsSFiniteKernel N] in
theorem strict_eq (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (x : Space 2) (w : ℝ → ℝ≥0∞) (c : ℝ),
      profileVersion α w 0 m.val c (t,x) (strictPast t (N ω)) =
        (sol heat w 0 m.val c (N ω) (t,x)).toReal := by
  have hfin : ∀ᵐ ω ∂P, ∀ j, N ω (finPart (intensity 2 α) j) < ∞ :=
    ae_all_iff.mpr fun j => ae_count_lt_top hN (measurableSet_finPart _ _) (measure_finPart_ne_top _ _)
  filter_upwards [hfin] with ω hf
  intro t x w c
  have hs : ∀ j, strictPast t (N ω) (finPart (intensity 2 α) j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (hf j).ne (Measure.restrict_le_self _)
  rw [profileVersion, finitize_apply_of_ne_top _ hs]
  apply congrArg ENNReal.toReal
  unfold sol
  exact congrArg (_ * ·) (tsum_congr fun k =>
    chain_strictPast heat w m.val t (N ω) k ((t:ℝ),x) le_rfl)

end Cutoff

namespace Profile
open Cutoff
variable (m : Profile)

/-- Predictable version of the limit for marks up to L. -/
def bandPredictable (N : Kernel Ω (Atom (Space 2))) (α β L : ℝ)
    (v : (ℝ≥0 × Ω) × Space 2) :=
  limitField m α β L (v.1.1,v.2) (strictPast v.1.1 (N v.1.2))

omit [IsSFiniteKernel N] in
theorem bandPredictable_meas :
    Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance]
      (m.bandPredictable N α β L) :=
  strict_meas (limitField_meas m)

omit [IsSFiniteKernel N] in
theorem bandPredictable_eq (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (x : Space 2),
      m.bandPredictable N α β L ((t,ω),x) = m.bandLimit N α β L (t,x) ω := by
  filter_upwards [strict_eq m hN] with ω h
  intro t x
  simp only [bandPredictable,limitField,field,h,bandLimit,bandAt]

/-- The same strict-past construction for the full field. -/
def fullPredictable (N : Kernel Ω (Atom (Space 2))) (α β : ℝ)
    (v : (ℝ≥0 × Ω) × Space 2) :=
  liminf (fun k => profileVersion α (weightTop β (invLevel k)) 0 m.val
    (massTop α β (invLevel k)) (v.1.1,v.2) (strictPast v.1.1 (N v.1.2))) atTop

omit [IsSFiniteKernel N] in
theorem fullPredictable_meas :
    Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance]
      (m.fullPredictable N α β) :=
  Measurable.liminf fun k => strict_meas
    (measurable_profileVersion α (measurable_weightTop β (invLevel k)) 0
      (massTop α β (invLevel k)) m.heatFlow.measurable)

omit [IsSFiniteKernel N] in
theorem fullPredictable_eq (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (x : Space 2),
      m.fullPredictable N α β ((t,ω),x) = m.full N α β (t,x) ω := by
  filter_upwards [strict_eq m hN] with ω h
  intro t x
  simp only [fullPredictable,h,full,step,top]

end Profile

end NonlinearEW.White

namespace NonlinearEW.Flat
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β L p T : ℝ}

/-- The large-cutoff comparison in real expectation notation. -/
theorem large (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h2 : α < 2) (hβ : 0 ≤ β) (hL : 0 < L)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    (∫ ω, |Profile.flat.full N α β q ω - Profile.flat.bandLimit N α β L q ω| ∂P) ≤
      2 * q.1 * (α * β * L^(1-α)) / (α-1) := by
  let m := Profile.flat
  have hm := ((m.full_at (N:=N) (α:=α) (β:=β) q).sub
    (m.bandLimit_at (N:=N) (α:=α) (β:=β) (L:=L) q)).aestronglyMeasurable (μ:=P)
  have h := m.large hN hα hβ hL h2 q hq
  rw [eLpNorm_one_eq_lintegral_eNorm hm, show m.val q = 1 from rfl, mul_one] at h
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) h
  rw [← integral_norm_eq_lintegral_eNorm hm, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (mul_nonneg (massTop_nonneg hα hβ hL) hq)] at he
  refine he.trans_eq ?_
  unfold massTop
  ring

theorem full_norm (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h2 : α < 2) (hβ : 0 ≤ β) (hT : 0 < T) :
    slabNorm P 1 T (Profile.flat.full N α β) = 1 := by
  have h (q : SpaceTime 2) (hq : 0 ≤ q.1) :
      eLpNorm (Profile.flat.full N α β q) 1 P = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Profile.flat.full_at q).aestronglyMeasurable,
      Profile.flat.full_enorm hN hα h2 hβ hq]
    rfl
  refine le_antisymm (iSup_le fun q => (h q.val q.property.1.le).le) ?_
  exact le_iSup_of_le (⟨(T,0),hT,le_rfl⟩ : {q : SpaceTime 2 // q.1 ∈ Ioc 0 T})
    (h (T,0) hT.le).ge

/-- Lemma 2.1 for the flat solution. Both limits are actual jointly measurable
fields. Their convergence uses the whole right-neighborhood filter at zero. -/
theorem cutlemma (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hT : 0 < T) (hp : α < p) (hp2 : p < 2) :
    let m := Profile.flat
    Measurable (uncurry (m.bandLimit N α β L)) ∧
    Measurable (uncurry (m.full N α β)) ∧
    Tendsto (fun b => slabNorm P (ENNReal.ofReal p) T
      (m.bandAt N α β b L - m.bandLimit N α β L)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun b => slabNorm P 1 T (m.topAt N α β b - m.full N α β))
      (𝓝[>] 0) (𝓝 0) ∧
    slabNorm P (ENNReal.ofReal p) T (m.bandLimit N α β L) < ∞ ∧
    slabNorm P 1 T (m.full N α β) = 1 ∧
    (∀ q : SpaceTime 2, 0 ≤ q.1 →
      MemLp (m.bandLimit N α β L q) (ENNReal.ofReal p) P ∧
      Integrable (m.full N α β q) P ∧
      (∀ ω, 0 ≤ m.bandLimit N α β L q ω ∧ 0 ≤ m.full N α β q ω) ∧
      (∫ ω, m.bandLimit N α β L q ω ∂P) = 1 ∧
      (∫ ω, m.full N α β q ω ∂P) = 1 ∧
      (∫ ω, |m.full N α β q ω - m.bandLimit N α β L q ω| ∂P) ≤
        2 * q.1 * (α * β * L^(1-α)) / (α-1)) := by
  let m := Profile.flat
  have h2 := hp.trans hp2
  refine ⟨m.bandLimit_meas,m.full_meas,m.band_uniform hN hα hβ hL hp hp2 T,
    m.top_uniform hN hα hβ h2 T,
    (m.bandLimit_uniform_bound hN hα hβ hL hp hp2 T).trans_lt ENNReal.ofReal_lt_top,
    full_norm hN hα h2 hβ hT,?_⟩
  intro q hq
  have hm : m.real q = 1 := ENNReal.toReal_one
  exact ⟨m.bandLimit_memLp hN hα hβ hL hp hp2 q hq,m.full_int hN hα hβ hq,
    fun ω => ⟨m.bandLimit_nonneg q ω,m.full_nonneg q ω⟩,
    (m.bandLimit_mean hN hα hβ hL hp hp2 q hq).trans hm,
    (m.full_mean hN hα h2 hβ hq).trans hm,large hN hα h2 hβ hL q hq⟩

end NonlinearEW.Flat
