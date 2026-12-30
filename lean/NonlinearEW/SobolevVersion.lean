import NonlinearEW.SobolevConvolution
import NonlinearEW.SobolevEmbed

/-!
# Measurable negative Sobolev versions of localized random fields

A pointwise moment bound suffices at every exponent allowed by the planar
embedding. All choices are unique up to null sets. The bound on the norm
of a version keeps the full spatial integral, for use with dominated
convergence when a family of lower cutoffs is removed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar

variable {e r s : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {φ : Cutoff Space2} {u v : Ω → Space 2 → ℝ} {X Y : Ω → H^{s}(Space2)}

/-- The localized density, before passage to a distribution. -/
def spatial (φ : Cutoff Space2) (v : Space 2 → ℝ) (x : Space2) : ℂ :=
  ↑(φ.val x * v x.ofLp)

lemma measurable_spatial (φ : Cutoff Space2) (hu : Measurable (uncurry u)) :
    Measurable (uncurry (fun ω => spatial φ (u ω))) :=
  Complex.continuous_ofReal.measurable.comp
    ((φ.smooth.continuous.measurable.comp measurable_snd).mul
      (hu.comp (measurable_fst.prodMk ((WithLp.measurable_ofLp 2 (Space 2)).comp measurable_snd))))

lemma enorm_spatial (φ : Cutoff Space2) (v : Space 2 → ℝ) (x : Space2) :
    ‖spatial φ v x‖ₑ = ‖φ.val x‖ₑ * ‖v x.ofLp‖ₑ := by
  rw [spatial,← ofReal_norm, Complex.norm_real,ofReal_norm,eNorm_mul]

/-- A measurable version with equality of distributions almost surely. -/
structure Version (P : Measure Ω) (φ : Cutoff Space2)
    (u : Ω → Space 2 → ℝ) (X : Ω → H^{s}(Space2)) : Prop where
  meas : Measurable X
  rep : ∀ᵐ ω ∂P, Represents (spatial φ (u ω)) (X ω)

lemma Version.unique (h : Version P φ u X) (h' : Version P φ u Y) :
    X =ᵐ[P] Y := by
  filter_upwards [h.rep,h'.rep] with ω hx hy
  exact hx.unique hy

lemma Version.sub (h : Version P φ u X) (h' : Version P φ v Y) :
    Version P φ (fun ω x => u ω x - v ω x) (fun ω => X ω - Y ω) := by
  refine ⟨h.meas.sub h'.meas,?_⟩
  filter_upwards [h.rep,h'.rep] with ω hx hy
  refine (hx.sub hy).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply,spatial,mul_sub,Complex.ofReal_sub]

lemma Version.smul (h : Version P φ u X) (a : ℝ) :
    Version P φ (fun ω x => a * u ω x) (fun ω => a • X ω) := by
  refine ⟨measurable_const.smul h.meas,?_⟩
  filter_upwards [h.rep] with ω hx
  refine (hx.smul a).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply,spatial,Complex.real_smul,Complex.ofReal_mul]
  ring

/-- Admissible spatial exponents. -/
structure Range (e r : ℝ) : Prop where
  lo : 1 < e
  hi : e < 2
  index : 2/e - 1 < r

lemma Range.pos (h : Range e r) : 0 < e := zero_lt_one.trans h.lo

lemma Range.embedding (h : Range e r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space2 → ℂ, Integrable f → Integrable (fun x => ‖f x‖^e) →
      ∃ v : H^{-r}(Space2), Represents f v ∧ ‖v‖ ≤ C * (∫ x, ‖f x‖^e)^(1/e) :=
  Sobolev.embedding (by simp [Space2]) h.lo h.hi h.index

def Range.constant (h : Range e r) := h.embedding.choose

lemma Range.nn (h : Range e r) : 0 ≤ h.constant := h.embedding.choose_spec.1

lemma enorm_pow_eq (he : 0 ≤ e) {A : Type*} [NormedAddCommGroup A] (x : A) :
    ‖x‖ₑ^e = ENNReal.ofReal (‖x‖^e) := by
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he]

lemma Range.int (h : Range e r) {w : Space 2 → ℝ} (hm : Measurable (spatial φ w))
    (hi : (∫⁻ x, ‖spatial φ w x‖ₑ^e) < ∞) :
    Integrable (spatial φ w) ∧ Integrable (fun x => ‖spatial φ w x‖^e) := by
  have hp : Integrable (fun x => ‖spatial φ w x‖^e) := by
    simp_rw [enorm_pow_eq h.pos.le] at hi
    exact ⟨(hm.norm.pow_const _).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)).mpr hi⟩
  have hk : Integrable ((tsupport φ.val).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
      (integrableOn_const φ.compact.measure_lt_top.ne)
  refine ⟨(hk.add hp).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_),hp⟩
  simp only [Pi.add_apply]
  by_cases hx : x ∈ tsupport φ.val
  · rw [indicator_of_mem hx]
    rcases le_total ‖spatial φ w x‖ 1 with hw|hw
    · exact hw.trans (le_add_of_nonneg_right (by positivity))
    exact (Real.self_le_rpow_of_one_le hw h.lo.le).trans (le_add_of_nonneg_left zero_le_one)
  · rw [indicator_of_notMem hx,zero_add]
    simp [spatial,image_eq_zero_of_notMem_tsupport hx,Real.zero_rpow h.pos.ne']

lemma Range.represent (h : Range e r) {w : Space 2 → ℝ} (hm : Measurable (spatial φ w))
    (hi : (∫⁻ x, ‖spatial φ w x‖ₑ^e) < ∞) :
    ∃ v : H^{-r}(Space2), Represents (spatial φ w) v ∧
      ‖v‖ₑ^e ≤ ENNReal.ofReal (h.constant^e) * ∫⁻ x, ‖spatial φ w x‖ₑ^e := by
  obtain ⟨hw,hp⟩ := h.int hm hi
  obtain ⟨v,hv,hb⟩ := h.embedding.choose_spec.2 _ hw hp
  refine ⟨v,hv,?_⟩
  simp_rw [enorm_pow_eq h.pos.le]
  have hn : ∀ᵐ x ∂volume, 0 ≤ ‖spatial φ w x‖^e := ae_of_all _ fun x => by positivity
  have hx := integral_nonneg_of_ae hn
  rw [← ofReal_integral_eq_lintegral_ofReal hp hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h.nn _)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.rpow_le_rpow (norm_nonneg v) hb h.pos.le).trans
  change (h.constant * (∫ x, ‖spatial φ w x‖^e)^(1/e))^e ≤ _
  rw [Real.mul_rpow h.nn (by positivity),← Real.rpow_mul hx,one_div_mul_cancel h.pos.ne',
    Real.rpow_one]

def mass (P : Measure Ω) (φ : Cutoff Space2) (u : Ω → Space 2 → ℝ) (e : ℝ) :=
  ∫⁻ ω, ∫⁻ x, ‖spatial φ (u ω) x‖ₑ^e ∂volume ∂P

def windowMass (φ : Cutoff Space2) (e : ℝ) := ∫⁻ x, ‖φ.val x‖ₑ^e

lemma windowMass_lt_top (φ : Cutoff Space2) (he : 0 < e) : windowMass φ e < ∞ := by
  have h : HasCompactSupport (fun x => ‖φ.val x‖^e) :=
    φ.compact.comp_left (g:=fun a => ‖a‖^e) (by simp [Real.zero_rpow he.ne'])
  have hi := (φ.smooth.continuous.norm.rpow_const (fun _ => Or.inr he.le)
    ).integrable_of_hasCompactSupport h (μ:=volume)
  unfold windowMass
  simp_rw [enorm_pow_eq he.le,← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => by positivity)]
  exact ENNReal.ofReal_lt_top

lemma measurable_mass (φ : Cutoff Space2) (hu : Measurable (uncurry u)) (e : ℝ) :
    Measurable (fun ω => ∫⁻ x, ‖spatial φ (u ω) x‖ₑ^e) :=
  ((measurable_spatial φ hu).eNorm.pow_const e).lintegral_prod_right'

lemma mass_le [SFinite P] (φ : Cutoff Space2) (hu : Measurable (uncurry u))
    (he : 0 ≤ e) {B : ℝ≥0∞} (hb : ∀ x, (∫⁻ ω, ‖u ω x‖ₑ^e ∂P) ≤ B) :
    mass P φ u e ≤ windowMass φ e * B := by
  unfold mass windowMass
  rw [lintegral_lintegral_swap ((measurable_spatial φ hu).eNorm.pow_const e).aemeasurable,
    ← lintegral_mul_const B (φ.smooth.continuous.measurable.eNorm.pow_const _)]
  refine lintegral_mono fun x => ?_
  simp_rw [enorm_spatial,ENNReal.mul_rpow_of_nonneg _ _ he]
  rw [lintegral_const_mul _ (f:=fun ω => ‖u ω x.ofLp‖ₑ^e) ((hu.comp (measurable_id.prodMk
    (measurable_const (a:=x.ofLp)))).eNorm.pow_const e)]
  exact mul_le_mul_right (hb _) _

lemma Range.version_of_mass (h : Range e r) (hu : Measurable (uncurry u))
    (hi : mass P φ u e < ∞) : ∃ X : Ω → H^{-r}(Space2), Version P φ u X := by
  let S := {ω | (∫⁻ x, ‖spatial φ (u ω) x‖ₑ^e) < ∞}
  have hS : MeasurableSet S := measurableSet_lt (measurable_mass φ hu e) measurable_const
  classical
  let F := fun ω x => if ω ∈ S then spatial φ (u ω) x else 0
  have hm : Measurable (uncurry F) :=
    Measurable.ite (hS.preimage measurable_fst) (measurable_spatial φ hu) measurable_const
  have hx (ω) : ∃ v : H^{-r}(Space2), Represents (F ω) v := by
    by_cases hω : ω ∈ S
    · obtain ⟨v,hv,_⟩ := h.represent (φ:=φ) (w:=u ω)
        ((measurable_spatial φ hu).comp ((measurable_const (a:=ω)).prodMk measurable_id)) hω
      exact ⟨v,by simpa [F,hω] using hv⟩
    · exact ⟨0,by simpa [F,hω] using (Represents.zero (E:=Space2) (-r))⟩
  choose X hX using hx
  refine ⟨X,Represents.measurable hm hX,?_⟩
  filter_upwards [ae_lt_top (measurable_mass φ hu e) hi.ne] with ω hω
  change ω ∈ S at hω
  simpa [F,hω] using hX ω

lemma Version.moment {X : Ω → H^{-r}(Space2)} (hX : Version P φ u X)
    (h : Range e r) (hu : Measurable (uncurry u)) (hi : mass P φ u e < ∞) :
    (∫⁻ ω, ‖X ω‖ₑ^e ∂P) ≤ ENNReal.ofReal (h.constant^e) * mass P φ u e := by
  unfold mass
  rw [← lintegral_const_mul _ (measurable_mass φ hu e)]
  apply lintegral_mono_ae
  filter_upwards [hX.rep,ae_lt_top (measurable_mass φ hu e) hi.ne] with ω hω hi'
  obtain ⟨v,hv,hb⟩ := h.represent (φ:=φ) (w:=u ω)
    ((measurable_spatial φ hu).comp ((measurable_const (a:=ω)).prodMk measurable_id)) hi'
  rw [hω.unique hv]
  exact hb

lemma Version.l1 [IsProbabilityMeasure P] {X : Ω → H^{-r}(Space2)} (hX : Version P φ u X)
    (h : Range e r) (hu : Measurable (uncurry u)) (hi : mass P φ u e < ∞) :
    (∫⁻ ω, ‖X ω‖ₑ ∂P) ≤ (ENNReal.ofReal (h.constant^e) * mass P φ u e) ^ (1/e) := by
  have hh := lintegral_rpow_le_rpow_lintegral_mul (μ:=P) hX.meas.eNorm zero_lt_one h.lo
  simp only [ENNReal.rpow_one,measure_univ,ENNReal.one_rpow,mul_one] at hh
  exact hh.trans (ENNReal.rpow_le_rpow (hX.moment h hu hi) (one_div_nonneg.mpr h.pos.le))

end Planar
end NonlinearEW.Sobolev
