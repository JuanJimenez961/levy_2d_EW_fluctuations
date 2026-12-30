import NonlinearEW.SobolevInterpolation
import NonlinearEW.HilbertDeleteRate
import NonlinearEW.L1Pass

/-!
# Sobolev versions of the flat field and both finite truncations

A uniform order-e moment passes to the original flat solution by Fatou's
lemma. The intermediate exponent from the interpolation theorem then
gives convergence in mean in the negative Sobolev space. All fields below
are centered at the flat initial condition.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β T e r ℓ : ℝ}
  {φ : Cutoff Space2}

def field (N : Kernel Ω Profile.Z) (α β T : ℝ) (ω : Ω) (x : Space 2) :=
  Profile.flat.full N α β (T,x) ω - 1

def stepField (N : Kernel Ω Profile.Z) (α β T : ℝ) (k : ℕ) (ω : Ω) (x : Space 2) :=
  Profile.flat.step N α β (T,x) k ω - 1

def bandField (N : Kernel Ω Profile.Z) (α β T : ℝ) (k : ℕ) (ω : Ω) (x : Space 2) :=
  (Profile.flat.band α β (invLevel k) (N ω) (T,x)).toReal - 1

lemma field_meas : Measurable (uncurry (field N α β T)) :=
  ((Profile.flat.full_meas (N:=N) (α:=α) (β:=β)).comp
    ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).sub measurable_const

lemma stepField_meas (k : ℕ) : Measurable (uncurry (stepField N α β T k)) :=
  ((Profile.flat.top_meas (N:=N) (α:=α) (β:=β) (a:=invLevel k)).ennreal_toReal.comp
    ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).sub measurable_const

lemma bandField_meas (k : ℕ) : Measurable (uncurry (bandField N α β T k)) :=
  ((Profile.flat.band_meas (N:=N) (α:=α) (β:=β) (a:=invLevel k)).ennreal_toReal.comp
    ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).sub measurable_const

omit [IsProbabilityMeasure P] in
lemma diff_moment (he : 1 < e) (he₂ : e < 2) {f g : Ω → ℝ}
    (hf : Measurable f) :
    (∫⁻ ω, ‖f ω - g ω‖ₑ^e ∂P) ≤
      2 * ((∫⁻ ω, ‖f ω‖ₑ^e ∂P) + ∫⁻ ω, ‖g ω‖ₑ^e ∂P) := by
  rw [← lintegral_add_left (hf.eNorm.pow_const _),← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ω => ?_
  apply (ENNReal.rpow_le_rpow eNorm_sub_le (zero_lt_one.trans he).le).trans
  apply (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ he.le).trans
  apply mul_le_mul_left _ _
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith : e - 1 ≤ 1)).trans_eq (ENNReal.rpow_one _)

lemma centered_moment (he : 1 < e) (he₂ : e < 2) {f : Ω → ℝ}
    (hf : Measurable f) (hb : (∫⁻ ω, ‖f ω‖ₑ^e ∂P) ≤ 8) :
    (∫⁻ ω, ‖f ω - 1‖ₑ^e ∂P) ≤ 18 := by
  apply (diff_moment (P:=P) (g:=fun _ => 1) he he₂ hf).trans
  refine (mul_le_mul_right (add_le_add hb le_rfl) _).trans ?_
  norm_num

/-- Explicit row hypotheses for the moment and comparison estimates. -/
structure Row (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β e T : ℝ) : Prop where
  mecke : SatisfiesMecke N P (intensity 2 α)
  left : 1 < α
  right : α < 2
  beta : 0 < β
  time : 0 < T
  lo : 1 < e
  adm : High.Admissible α β e T

namespace Row

variable (h : Row N P α β e T)
include h

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma hi : e < 2 := h.adm.exponent.trans h.right

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma scale : 0 < fluctScale α β := fluctScale_pos h.left h.right h.beta

lemma band_moment (k : ℕ) (x : Space 2) :
    (∫⁻ ω, ‖bandField N α β T k ω x‖ₑ^e ∂P) ≤ 18 := by
  have hm : Measurable (fun ω => (Profile.flat.band α β (invLevel k) (N ω) (T,x)).toReal) := by
    have hh := (Profile.flat.band_meas (N:=N) (α:=α) (β:=β) (a:=invLevel k)).ennreal_toReal.comp
      (show Measurable (fun ω : Ω => ((T,x),ω)) by fun_prop)
    exact hh
  unfold bandField
  refine centered_moment h.lo h.hi hm ?_
  have hh := High.band_pow h.mecke h.left h.beta.le (invLevel_pos k) (inverse_le β k)
    (mid_left h.right) (mid_right h.right) (zero_lt_one.trans h.lo)
    (h.adm.exponent.trans (mid_left h.right)) h.adm.cost_small (T,x) h.time.le le_rfl
  refine le_trans (lintegral_mono ?_) (hh.trans (by norm_num))
  intro ω
  dsimp only
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans h.lo).le

lemma step_moment (k : ℕ) (x : Space 2) :
    (∫⁻ ω, ‖stepField N α β T k ω x‖ₑ^e ∂P) ≤ 18 := by
  unfold stepField
  refine centered_moment h.lo h.hi (f:=Profile.flat.step N α β (T,x) k)
    (Profile.flat.top_at (N:=N) (α:=α) (β:=β) (a:=invLevel k) (T,x)).ennreal_toReal ?_
  have hh := High.band_pow h.mecke h.left h.beta.le (invLevel_pos k) (inverse_le β k)
    (mid_left h.right) (mid_right h.right) (zero_lt_one.trans h.lo)
    (h.adm.exponent.trans (mid_left h.right)) h.adm.cost_small (T,x) h.time.le le_rfl
  have ht := High.top_excess h.mecke h.left h.beta.le (invLevel_pos k) (inverse_le β k)
    (mid_left h.right) (mid_right h.right) h.lo h.adm.exponent h.adm.cost_small
    h.adm.bridge_small h.adm.large_small (T,x) h.time.le le_rfl
  refine le_trans (lintegral_mono ?_) (ht.trans ((add_le_add hh
    (ENNReal.ofReal_le_ofReal h.adm.large_small)).trans (by norm_num)))
  intro ω
  change ‖(Profile.flat.top α β (invLevel k) (N ω) (T,x)).toReal‖ₑ^e ≤ _
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans h.lo).le

lemma field_moment (x : Space 2) :
    (∫⁻ ω, ‖field N α β T ω x‖ₑ^e ∂P) ≤ 18 := by
  have hm (k) : Measurable (fun ω => ‖stepField N α β T k ω x‖ₑ^e) :=
    ((stepField_meas k).comp (measurable_id.prodMk measurable_const)).eNorm.pow_const _
  have hh := lintegral_liminf_le (μ:=P) (u:=atTop) hm
  refine le_trans (lintegral_mono_ae ?_) (hh.trans ?_)
  · filter_upwards [Profile.flat.step_ae (q:=(T,x)) h.mecke h.left h.beta.le h.time.le]
      with ω hω
    exact ((hω.sub_const 1).eNorm.ennrpow_const e).liminf_eq.symm.le
  · rw [← liminf_const (f:=atTop (α:=ℕ)) (18:ℝ≥0∞)]
    exact liminf_le_liminf (Eventually.of_forall (fun k => h.step_moment k x))

lemma field_version (he : Range e r) (φ : Cutoff Space2) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ (field N α β T) X :=
  he.version φ field_meas (by norm_num : (18:ℝ≥0∞)<∞) h.field_moment

lemma step_version (he : Range e r) (φ : Cutoff Space2) (k : ℕ) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ (stepField N α β T k) X :=
  he.version φ (stepField_meas k) (by norm_num : (18:ℝ≥0∞)<∞) (h.step_moment k)

lemma band_version (he : Range e r) (φ : Cutoff Space2) (k : ℕ) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ (bandField N α β T k) X :=
  he.version φ (bandField_meas k) (by norm_num : (18:ℝ≥0∞)<∞) (h.band_moment k)

lemma lower_limit {X : Ω → H^{-r}(Space2)} {Y : ℕ → Ω → H^{-r}(Space2)}
    (hℓ : Range ℓ r) (hle : ℓ < e) (hX : Version P φ (field N α β T) X)
    (hY : ∀ k, Version P φ (stepField N α β T k) (Y k)) :
    Tendsto (fun k => ∫⁻ ω, ‖Y k ω - X ω‖ₑ ∂P) atTop (𝓝 0) := by
  let w := fun k ω x => stepField N α β T k ω x - field N α β T ω x
  have hm (k) : Measurable (uncurry (w k)) :=
    (stepField_meas k).sub field_meas
  refine version_limit hℓ hle hm (by norm_num : (72:ℝ≥0∞)<∞) ?_ ?_
    (fun k => (hY k).sub hX)
  · intro k x
    have ht : Measurable (fun ω => stepField N α β T k ω x) :=
      (Profile.flat.top_at (N:=N) (α:=α) (β:=β)
        (a:=invLevel k) (T,x)).ennreal_toReal.sub measurable_const
    exact (diff_moment (P:=P) (g:=fun ω => field N α β T ω x) h.lo h.hi ht).trans
      ((mul_le_mul_right (add_le_add (h.step_moment k x) (h.field_moment x)) _).trans
        (by norm_num))
  · intro x
    simpa only [w,stepField,field,sub_sub_sub_cancel_right] using Profile.flat.full_l1
      (q:=(T,x)) h.mecke h.left h.right h.beta.le h.time.le

lemma normalized_delete (k : ℕ) (x : Space 2) :
    (∫⁻ ω, ‖(fluctScale α β)⁻¹ * (stepField N α β T k ω x -
      bandField N α β T k ω x)‖ₑ^e ∂P) ≤ ENNReal.ofReal (High.normalizedDeletion α β e T) := by
  have hi := High.remove_high_power h.mecke h.left h.beta.le (invLevel_pos k) (inverse_le β k)
    (mid_left h.right) (mid_right h.right) h.lo h.adm.exponent h.adm.cost_small
    h.adm.bridge_small h.adm.large_small x h.time.le
  have hp := zero_lt_one.trans h.lo
  simp_rw [stepField,bandField,sub_sub_sub_cancel_right,eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top).ne,
    Real.eNorm_eq_ofReal (inv_pos.mpr h.scale).le,
    ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr h.scale).le hp.le,
    Real.inv_rpow h.scale.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h.scale _),
    High.normalizedDeletion,ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h.scale _),
    ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right hi _

lemma deletion_bound {X Y : Ω → H^{-r}(Space2)} (he : Range e r) (k : ℕ)
    (hX : Version P φ (stepField N α β T k) X) (hY : Version P φ (bandField N α β T k) Y) :
    (∫⁻ ω, ‖(fluctScale α β)⁻¹ • (X ω - Y ω)‖ₑ ∂P) ≤
      he.cost φ (ENNReal.ofReal (High.normalizedDeletion α β e T)) := by
  refine ((hX.sub hY).smul _).bound he ?_ ENNReal.ofReal_lt_top (h.normalized_delete k)
  exact measurable_const.mul ((stepField_meas k).sub (bandField_meas k))

end Row
end Planar
end NonlinearEW.Sobolev
