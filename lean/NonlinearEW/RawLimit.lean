import NonlinearEW.RawRetention

/-! Limits for the large and small transformed jumps on a stopped field. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H : Field d Ω} {l : ℕ → ℝ}

theorem first_gap (hR : ξ.RealPredictable R) (hf : finite ξ R)
    (hz : ∀ᵐ z ∂ξ.ν, 0 < z) (hl : Tendsto l atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => ξ.centered (raw R (l n))) atTop (ξ.centered R) := by
  let F := fun n ω a => raw R (l n) ω a - R ω a
  have hp (n) : ξ.RealPredictable (F n) := (raw_pred hR _).difference hR
  have hb (n ω v) : ‖F n ω v‖ₑ ≤ ‖R ω v‖ₑ := by
    unfold F raw
    split <;> simp
  have hf' (n : ℕ) : finite ξ (raw R (l n)) := smaller hf (raw_le R _)
  have eq (n) : (fun ω => ξ.centered (raw R (l n)) ω - ξ.centered R ω) =ᵐ[P]
      ξ.centered (F n) := by
    have hr := raw_pred hR (l n)
    filter_upwards [hr.integrable_sample (hf' n),hr.integrable_path (hf' n),
      hR.integrable_sample hf,hR.integrable_path hf] with ω a b c e
    dsimp only [Noise.centered,F]
    rw [integral_sub a c,integral_sub b e]
    ring
  have ht : Tendsto (fun n => ∫⁻ ω, ∫⁻ v, ‖F n ω v‖ₑ ∂ξ.intensity ∂P) atTop (𝓝 0) := by
    have hm (n) : Measurable (fun t : Ω × Mark d => ‖F n t.1 t.2‖ₑ) := (hp n).measurable.eNorm
    let B := fun t : Ω × Mark d => ‖R t.1 t.2‖ₑ
    have hB : (∫⁻ t, B t ∂P.prod ξ.intensity) ≠ ∞ := by
      rw [lintegral_prod B (show Measurable B from hR.measurable.eNorm).aemeasurable]
      exact hf
    have hh : ∀ᵐ t ∂P.prod ξ.intensity, 0 < t.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hz)
    have h := tendsto_lintegral_of_dominated_convergence (f:=fun _ => 0) B hm
      (fun n => ae_of_all _ fun t => hb n t.1 t.2) hB (by
        filter_upwards [hh] with t ht
        apply tendsto_const_nhds.congr'
        filter_upwards [hl.eventually_lt_const ht] with n hne
        simp [F,raw,hne])
    rw [lintegral_zero] at h
    exact h.congr fun n => lintegral_prod (μ:=P) (ν:=ξ.intensity)
      (fun t : Ω × Mark d => ‖F n t.1 t.2‖ₑ) (hm n).aemeasurable
  apply StablePAM.tendstoInMeasure_of_lintegral (fun n =>
    ((ξ.centered_aemeasurable (raw_pred hR _) (hf' n)).sub
      (ξ.centered_aemeasurable hR hf)).aestronglyMeasurable)
  have h' := ENNReal.Tendsto.const_mul (a:=2) ht (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => zero_le) fun n => le_trans ?_ (ξ.centered_first (hp n))
  exact (lintegral_congr_ae ((eq n).mono fun _ he => congrArg (‖·‖ₑ) he)).le

theorem square_gap (hR : ξ.RealPredictable R)
    (hq : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hz : ∀ᵐ z ∂ξ.ν, 0 < z) (hl : Tendsto l atTop (𝓝 0))
    (hf : ∀ n, finite ξ (raw R (l n))) {Z : Ω → ℝ} (hZ : ξ.CompensatedL2 R Z) :
    TendstoInMeasure P (fun n => ξ.centered (raw R (l n))) atTop Z := by
  have h := StablePAM.tendstoInMeasure_add (centered_gap hR hq hz hl hf)
    (hZ.converges hR hq)
  simpa only [sub_add_cancel,zero_add] using h

def big (H : Field d Ω) := retain (jump H) 0

theorem big_pred (hH : ξ.Predictable H) : ξ.RealPredictable (big H) := hH.jump.truncate 0

theorem big_eq (h : ℝ) : h = LevyIntegration.above 0 h + χ h := by
  simp only [LevyIntegration.above,χ,Nat.cast_zero,zero_add,div_one,← not_le,ite_not]
  split_ifs <;> simp

theorem raw_decomp (hH : ξ.Predictable H) (a : ℝ)
    (hf : finite ξ (raw (jump H) a)) :
    ξ.centered (raw (jump H) a) =ᵐ[P] ξ.centered (raw (big H) a) +
      ξ.centered (raw (fun ω v => χ (jump H ω v)) a) := by
  have hA := raw_pred (big_pred hH) a
  have hB := raw_pred (hH.jump.realtest measurable_χ) a
  have hfA : finite ξ (raw (big H) a) := by
    apply smaller hf
    intro ω v
    unfold raw big retain
    split
    · exact above_le _ _
    · exact le_rfl
  have hfB : finite ξ (raw (fun ω v => χ (jump H ω v)) a) := by
    apply smaller hf
    intro ω v
    unfold raw
    split
    · dsimp only [χ]; split <;> simp
    · exact le_rfl
  filter_upwards [hA.integrable_path hfA,hB.integrable_path hfB,
    hA.integrable_sample hfA,hB.integrable_sample hfB] with ω h₁ h₂ h₃ h₄
  have he : raw (jump H) a ω = fun v =>
      raw (big H) a ω v + raw (fun ω v => χ (jump H ω v)) a ω v := by
    funext v
    unfold raw
    split
    · exact big_eq _
    · simp
  rw [Pi.add_apply,Noise.centered,he,integral_add h₁ h₂,integral_add h₃ h₄]
  unfold Noise.centered
  ring

end NonlinearEW.Transport
