import NonlinearEW.StableDomain
import StablePAM.Solution.MildEq

/-!
# Raw mark cutoffs and absolute jump cutoffs

We first compare the two cutoffs on a square integrable marked field.
Retaining a point according to z and retaining it according to |Hz| have
different effects even when H is deterministic.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H : Field d Ω} {l : ℕ → ℝ}

def raw (R : MarkField d Ω) (a : ℝ) : MarkField d Ω :=
  fun ω v => if a < v.2 then R ω v else 0

theorem raw_pred (hR : ξ.RealPredictable R) (a : ℝ) : ξ.RealPredictable (raw R a) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd) hR.measurable
    measurable_const, ?_⟩
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    hR.predictable measurable_const

omit [MeasurableSpace Ω] in
theorem raw_le (R : MarkField d Ω) (a : ℝ) (ω : Ω) (v : Mark d) :
    ‖raw R a ω v‖ₑ ≤ ‖R ω v‖ₑ := by
  unfold raw; split <;> simp

def finite (ξ : Noise d P) (R : MarkField d Ω) :=
  (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞

theorem smaller {S : MarkField d Ω} (hf : finite ξ R)
    (h : ∀ ω a, ‖S ω a‖ₑ ≤ ‖R ω a‖ₑ) : finite ξ S :=
  ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => h ω a)

omit [MeasurableSpace Ω] in
theorem gap_le (R : MarkField d Ω) (a : ℝ) (n : ℕ) (ω : Ω) (v : Mark d) :
    ‖raw R a ω v - retain R n ω v‖ₑ ≤ ‖R ω v‖ₑ := by
  unfold raw retain LevyIntegration.above
  split_ifs <;> simp

theorem gap_tendsto (hR : ξ.RealPredictable R)
    (hq : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hz : ∀ᵐ z ∂ξ.ν, 0 < z) (hl : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ∫⁻ v, ‖raw R (l n) ω v - retain R n ω v‖ₑ ^ (2:ℝ)
      ∂ξ.intensity ∂P) atTop (𝓝 0) := by
  let B := fun t : Ω × Mark d => ‖R t.1 t.2‖ₑ ^ (2:ℝ)
  let F := fun n (t : Ω × Mark d) =>
    ‖raw R (l n) t.1 t.2 - retain R n t.1 t.2‖ₑ ^ (2:ℝ)
  have hm : Measurable B := hR.measurable.eNorm.pow_const _
  have hn (n : ℕ) : Measurable (F n) :=
    ((raw_pred hR (l n)).difference (hR.truncate n)).measurable.eNorm.pow_const _
  have hf : (∫⁻ t, B t ∂P.prod ξ.intensity) ≠ ∞ := by
    rw [lintegral_prod _ hm.aemeasurable]
    exact hq
  have hb (n : ℕ) : F n ≤ᵐ[P.prod ξ.intensity] B := ae_of_all _ fun t =>
    ENNReal.rpow_le_rpow (gap_le R (l n) n t.1 t.2) (by norm_num)
  have hh : ∀ᵐ t ∂P.prod ξ.intensity, 0 < t.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hz)
  have ht : ∀ᵐ t ∂P.prod ξ.intensity, Tendsto (fun n => F n t) atTop (𝓝 0) := by
    filter_upwards [hh] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually_lt_const ht,eventually_above (R t.1 t.2)] with n hne hnr
    simp only [F,raw,ite_eq_left hne,retain,hnr,sub_self,eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)]
  have hh' := tendsto_lintegral_of_dominated_convergence (f:=fun _ => 0) B hn hb hf ht
  rw [lintegral_zero] at hh'
  exact hh'.congr fun n => lintegral_prod (μ:=P) (ν:=ξ.intensity) (F n) (hn n).aemeasurable

theorem centered_gap (hR : ξ.RealPredictable R)
    (hq : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hz : ∀ᵐ z ∂ξ.ν, 0 < z) (hl : Tendsto l atTop (𝓝 0))
    (hf : ∀ n, finite ξ (raw R (l n))) :
    TendstoInMeasure P (fun n ω => ξ.centered (raw R (l n)) ω -
      ξ.centered (retain R n) ω) atTop (fun _ => 0) := by
  have hw (n : ℕ) : finite ξ (retain R n) := retain_first_finite (by norm_num) n hq
  let A := fun n ω => ξ.centered (raw R (l n)) ω - ξ.centered (retain R n) ω
  have hA (n : ℕ) : AEMeasurable (A n) P :=
    (ξ.centered_aemeasurable (raw_pred hR _) (hf n)).sub
      (ξ.centered_aemeasurable (hR.truncate n) (hw n))
  have hlim : Tendsto (fun n => ∫⁻ ω, ‖A n ω‖ₑ ^ (2:ℝ) ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (gap_tendsto hR hq hz hl)
      (fun _ => zero_le) (fun n => Noise.centered_difference_le (raw_pred hR _)
        (hR.truncate n) (hf n) (hw n))
  apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top
  have hh := (ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hh
  refine hh.congr fun n => ?_
  change _ = eLpNorm (A n - (0 : Ω → ℝ)) _ _
  rw [sub_zero,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    ENNReal.ofNat_ne_top (hA n).aestronglyMeasurable,ENNReal.toReal_ofNat]
  rfl

end NonlinearEW.Transport
