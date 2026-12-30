import NonlinearEW.ExpansionCharacteristic

/-!
# Large-mark comparison for the fully compensated spatial observation
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b M : ℝ} (D : Flat.Probe)

def cappedField (N : Kernel Ω Z) (α β b : ℝ) (v : Space 2 × Ω) :=
  D.h v.1 * (flat.bandLimit N α β b (D.t,v.1) v.2 - 1)

lemma cappedField_meas (α β b : ℝ) : Measurable (cappedField D N α β b) := by
  have hm := (flat.bandLimit_meas (N:=N) (α:=α) (β:=β) (L:=b)).comp
    (show Measurable (fun v : Space 2 × Ω => ((D.t,v.1),v.2)) by fun_prop)
  exact (D.measurable.comp measurable_fst).mul (hm.sub_const 1)

lemma observation_eq (N : Kernel Ω Z) (α β : ℝ) (x : Space 2) (ω : Ω) :
    D.data.obsField N α β (x,ω) = D.h x * (flat.full N α β (D.t,x) ω - 1) := by
  change D.h x * (D.data.u N α β (D.t,x) ω - evolve (fun _ => 1) D.t x) = _
  rw [D.field N α β (D.t,x) D.ht,Flat.heat_one D.ht]

lemma solution_bound (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (hβ : 0 < β) (h : 0 < b) :
    Integrable (D.fluctuation N α β - truncated D N α β b) P ∧
    (∫ ω, |D.fluctuation N α β ω - truncated D N α β b ω| ∂P) ≤ escape D α β b := by
  let R := D.data.obsField N α β - cappedField D N α β b
  have ht (x : Space 2) : (∫⁻ ω, ‖R (x,ω)‖ₑ ∂P) ≤
      ‖D.h x‖ₑ * (2 * ENNReal.ofReal (massTop α β b * D.t)) := by
    simp only [R,Pi.sub_apply,observation_eq,cappedField,←mul_sub,sub_sub_sub_cancel_right,
      eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    have he := flat.large hN ha hβ.le h hb (D.t,x) D.ht.le
    rw [show flat.val (D.t,x) = 1 from rfl,mul_one,
      eLpNorm_one_eq_lintegral_eNorm
        (((flat.full_at _).sub (flat.bandLimit_at _)).aestronglyMeasurable)] at he
    exact mul_le_mul' le_rfl he
  obtain ⟨hi,he⟩ := spatial_bound (D.data.obs_meas.sub (cappedField_meas D α β b))
    D.integrable (by finiteness) ht
  have hc := D.data.field_int hN ha hb hβ.le
  let V := fun ω => ∫ x, R (x,ω)
  have hv : Integrable V P := hi.integral_prod_right
  have hd : D.fluctuation N α β - truncated D N α β b =ᵐ[P]
      fun ω => V ω / fluctScale α β := by
    rw [← D.normalization]
    filter_upwards [hc.prod_left_ae,hi.prod_left_ae] with ω h₁ h₂
    have h₃ : Integrable (fun x => cappedField D N α β b (x,ω)) := by
      exact (h₁.sub h₂).congr (ae_of_all _ fun _ => sub_sub_cancel _ _)
    have h₄ : V ω = D.data.observation N α β ω - ∫ x, cappedField D N α β b (x,ω) :=
      integral_sub h₁ h₃
    rw [Pi.sub_apply,Data.normalized,truncated,←sub_div,h₄]
    rfl
  refine ⟨(hv.div_const _).congr hd.symm,?_⟩
  have hd' : (fun ω => |D.fluctuation N α β ω - truncated D N α β b ω|) =ᵐ[P]
      fun ω => ‖V ω‖ / fluctScale α β := by
    filter_upwards [hd] with ω hω
    rw [Pi.sub_apply] at hω
    rw [hω,abs_div,abs_of_pos (fluctScale_pos ha hb hβ),Real.norm_eq_abs]
  rw [integral_congr_ae hd',integral_div,escape]
  refine div_le_div_of_nonneg_right ?_ (fluctScale_pos ha hb hβ).le
  rw [integral_norm_eq_lintegral_eNorm hv.aestronglyMeasurable]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top D.integrable.hasFiniteIntegral.ne
    (by finiteness)) he
  rw [ENNReal.toReal_mul,← integral_norm_eq_lintegral_eNorm D.integrable.aestronglyMeasurable,
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal
      (mul_nonneg (massTop_nonneg ha hβ.le h) D.ht.le)] at hh
  exact hh

def size (α M : ℝ) := (2-α)/(α-1) * M^(1-α)

lemma size_nn (ha : 1 < α) (hb : α < 2) (hM : 1 ≤ M) : 0 ≤ size α M := by
  unfold size
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr ha.le))
    (Real.rpow_nonneg (zero_le_one.trans hM) _)

lemma cap_pos (ha : 1 < α) (hb : α < 2) (hM : 1 ≤ M) : 0 < ceiling α M :=
  mul_pos (zero_lt_one.trans_le hM) (cutoff_pos ha hb)

theorem solution_tail (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (hβ : 0 < β) (hM : 1 ≤ M) :
    Integrable (D.fluctuation N α β - truncated D N α β (ceiling α M)) P ∧
    (∫ ω, |D.fluctuation N α β ω - truncated D N α β (ceiling α M) ω| ∂P) ≤
      escapeCost D * size α M := by
  have ht := solution_bound D hN ha hb hβ (cap_pos ha hb hM)
  rw [ceiling,escape_eq D ha hb hβ (zero_le_one.trans hM)] at ht
  exact ht

end NonlinearEW.Sharp.Correction
