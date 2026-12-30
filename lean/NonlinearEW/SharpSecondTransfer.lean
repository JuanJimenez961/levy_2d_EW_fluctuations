import NonlinearEW.SharpSecondDuhamel

/-!
# Passing from two-sided truncations to the actual tested field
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

def fullCut (N : Kernel Ω Z) (α β : ℝ) (k : ℕ) (ω : Ω) :=
  D.data.observationCut N α β k ω / fluctScale α β

def escape (α β b : ℝ) := (∫ x, ‖D.h x‖) * (2 * (massTop α β b * D.t)) / fluctScale α β

def bandField (N : Kernel Ω Z) (α β a b : ℝ) (v : Space 2 × Ω) :=
  D.h v.1 * (flat.bandAt N α β a b (D.t,v.1) v.2 - 1)

lemma bandField_meas (α β a b : ℝ) : Measurable (bandField D N α β a b) := by
  have h := (flat.bandAt_meas (N:=N) (α:=α) (β:=β) (b:=a) (L:=b)).comp
    (show Measurable (fun v : Space 2 × Ω => ((D.t,v.1),v.2)) by fun_prop)
  exact (D.measurable.comp measurable_fst).mul (h.sub_const 1)

omit [IsSFiniteKernel N] in
lemma cutField_eq (N : Kernel Ω Z) (α β : ℝ) (k : ℕ) (x : Space 2) (ω : Ω) :
    D.data.cutField N α β k (x,ω) =
      D.h x * ((flat.top α β (invLevel k) (N ω) (D.t,x)).toReal - 1) := by
  change D.h x * (D.data.uCut N α β k (D.t,x) ω - evolve (fun _ => 1) D.t x) = _
  rw [D.cut_field N α β k (D.t,x) D.ht,Flat.heat_one D.ht]
  rfl

lemma cutField_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (k : ℕ) : Integrable (D.data.cutField N α β k) (volume.prod P) := by
  refine (spatial_bound (D.data.cut_meas k) D.integrable (c:=1+1) (by norm_num) ?_).1
  intro x
  have hm : Measurable (fun ω => (flat.top α β (invLevel k) (N ω) (D.t,x)).toReal) :=
    (flat.top_at (D.t,x)).ennreal_toReal
  simp_rw [cutField_eq,eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  refine mul_le_mul' le_rfl ?_
  refine (lintegral_mono fun ω => eNorm_sub_le).trans ?_
  rw [lintegral_add_left hm.eNorm,lintegral_const,eNorm_one,measure_univ,mul_one]
  apply add_le_add_left
  simp_rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans
    (top_mean flat hN hα hβ (invLevel_pos k) (D.t,x) D.ht.le).le

lemma fullCut_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (k : ℕ) : Integrable (fullCut D N α β k) P :=
  (cutField_int D hN hα hβ k).integral_prod_right.div_const _

lemma removed (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) {k : ℕ} (hb : invLevel k ≤ b) :
    Integrable (fun v => D.data.cutField N α β k v - bandField D N α β (invLevel k) b v)
      (volume.prod P) ∧
    (∫⁻ ω, ‖∫ x, D.data.cutField N α β k (x,ω) -
      bandField D N α β (invLevel k) b (x,ω)‖ₑ ∂P) ≤
      (∫⁻ x, ‖D.h x‖ₑ) * (2 * ENNReal.ofReal (massTop α β b * D.t)) := by
  refine spatial_bound ((D.data.cut_meas k).sub (bandField_meas D _ _ _ _))
    D.integrable (by finiteness) ?_
  intro x
  simp only [Pi.sub_apply,cutField_eq,bandField,← mul_sub,sub_sub_sub_cancel_right,eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  have h := remove_high flat hN hα hβ (invLevel_pos k) hb (D.t,x) D.ht.le
  rw [show flat.val (D.t,x) = 1 from rfl,mul_one] at h
  exact mul_le_mul' le_rfl h

lemma fullCut_error (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) {k : ℕ} (hb : invLevel k ≤ b) :
    (∫ ω, |fullCut D N α β k ω - Y D N α β (invLevel k) b ω| ∂P) ≤
      escape D α β b := by
  obtain ⟨hi,he⟩ := removed D hN hα hβ.le hb
  have hc := cutField_int D hN hα hβ.le k
  let V := fun ω => ∫ x, D.data.cutField N α β k (x,ω) - bandField D N α β (invLevel k) b (x,ω)
  have hv : Integrable V P := hi.integral_prod_right
  have hdiff : (fun ω => |fullCut D N α β k ω - Y D N α β (invLevel k) b ω|) =ᵐ[P]
      fun ω => ‖V ω‖ / fluctScale α β := by
    filter_upwards [hc.prod_left_ae,hi.prod_left_ae] with ω h₁ h₂'
    have h₃ : Integrable (fun x => bandField D N α β (invLevel k) b (x,ω)) := by
      apply (h₁.sub h₂').congr
      exact ae_of_all _ fun x => sub_sub_cancel _ _
    have h₄ : V ω = D.data.observationCut N α β k ω -
        ∫ x, D.h x * (flat.bandAt N α β (invLevel k) b (D.t,x) ω - 1) :=
      integral_sub h₁ h₃
    rw [fullCut,Y,← sub_div,abs_div,abs_of_pos (fluctScale_pos hα h₂ hβ),h₄,Real.norm_eq_abs]
  rw [integral_congr_ae hdiff,integral_div,escape]
  refine div_le_div_of_nonneg_right ?_ (fluctScale_pos hα h₂ hβ).le
  rw [integral_norm_eq_lintegral_eNorm hv.aestronglyMeasurable]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top D.integrable.hasFiniteIntegral.ne
    (by finiteness)) he
  rw [ENNReal.toReal_mul,← integral_norm_eq_lintegral_eNorm D.integrable.aestronglyMeasurable,
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal
      (mul_nonneg (massTop_nonneg hα hβ.le ((invLevel_pos k).trans_le hb)) D.ht.le)] at hh
  exact hh


def escapeCost := 2 * (∫ x, ‖D.h x‖) * D.t

lemma escapeCost_nn : 0 ≤ escapeCost D := by
  have h : 0 ≤ ∫ x, ‖D.h x‖ := integral_nonneg fun _ => norm_nonneg _
  unfold escapeCost
  positivity [D.ht]

theorem escape_eq (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 0 ≤ M) :
    escape D α β (M * Stein.cutoff α) =
      escapeCost D * ((2-α)/(α-1) * M^(1-α)) := by
  have he := Stein.inverse_power hα h₂ 1
  rw [Nat.cast_one,pow_one] at he
  have hh : β / fluctScale α β = noiseScale α := normalized_coupling hα h₂ hβ
  have hn := fluctScale_pos hα h₂ hβ
  rw [← hh] at he
  have ha := zero_lt_one.trans hα
  have hb := sub_pos.mpr hα
  rw [escape,escapeCost,massTop,Real.mul_rpow hM (show 0 ≤ Stein.cutoff α from (inv_pos.mpr (noiseScale_pos hα h₂)).le),
    show (2-α)/(α-1) = α / (α-1) * ((2-α)/α) by field_simp,← he]
  ring

theorem lip_compare {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (X ω) ∂P) - ∫ ω, f (Y ω) ∂P| ≤ ∫ ω, |X ω - Y ω| ∂P := by
  rw [← integral_sub (Stein.lip_int hf hX) (Stein.lip_int hf hY)]
  exact abs_integral_le_integral_abs.trans (integral_mono
    ((Stein.lip_int hf hX).sub (Stein.lip_int hf hY)).abs
    (hX.sub hY).abs (fun _ => Stein.lip hf _ _))

lemma fullCut_l1 (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) :
    Tendsto (fun k => ∫ ω, |fullCut D N α β k ω - D.fluctuation N α β ω| ∂P)
      atTop (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (D.data.observation_l1 hN hα h₂ hβ.le)
  have he := h.div_const (fluctScale α β)
  rw [ENNReal.toReal_zero,zero_div] at he
  apply he.congr
  intro k
  have hi : Integrable (D.data.observationCut N α β k) P :=
    (cutField_int D hN hα hβ.le k).integral_prod_right
  have hm : AEStronglyMeasurable
      (fun ω => D.data.observationCut N α β k ω - D.data.observation N α β ω) P :=
    (hi.sub (D.data.observation_int hN hα h₂ hβ.le)).aestronglyMeasurable
  rw [← D.normalization]
  simp only [Function.comp_def,fullCut,Data.normalized,← sub_div,abs_div,
    abs_of_pos (fluctScale_pos hα h₂ hβ),integral_div]
  exact congrArg (· / fluctScale α β) (integral_norm_eq_lintegral_eNorm hm).symm

theorem fullCut_limit (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    Tendsto (fun k => ∫ ω, f (fullCut D N α β k ω) ∂P) atTop
      (𝓝 (∫ ω, f (D.fluctuation N α β ω) ∂P)) := by
  have hi : Integrable (D.fluctuation N α β) P := by
    rw [← D.normalization]
    exact D.data.normalized_int hN hα h₂ hβ.le
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _)
    (fun k => lip_compare (fullCut_int D hN hα hβ.le k) hi hf) (fullCut_l1 D hN hα h₂ hβ)

end NonlinearEW.Sharp
