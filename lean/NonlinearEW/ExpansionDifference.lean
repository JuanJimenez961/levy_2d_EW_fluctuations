import NonlinearEW.ExpansionGap

/-! Comparison of two ordered integrals for integrable kernels. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {L₁ L₂ : Z → Z → ℝ} {G₁ G₂ : Z → Env → ℝ}
  {δ : ℝ}

include hN in
lemma comp_distance (h₁ : First N P α G₁) (h₂ : First N P α G₂) :
    (∫⁻ ω, ‖compInt G₁ (intensity 2 α) (N ω) -
      compInt G₂ (intensity 2 α) (N ω)‖ₑ ∂P) ≤
      2 * ∫⁻ z, ∫⁻ ω, ‖G₁ z (N ω) - G₂ z (N ω)‖ₑ ∂P ∂intensity 2 α := by
  have h := h₁.sub h₂
  have hm : Measurable (uncurry (fun z ω => ‖G₁ z (N ω) - G₂ z (N ω)‖ₑ)) :=
    (measurable_comp_kernel h.meas).eNorm
  have hb := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ) h.meas (by simp) h.pred
  have hc := congrArg (fun i : ℝ≥0∞ => 2*i)
    (lintegral_lintegral_swap (μ:=intensity 2 α) (ν:=P) hm.aemeasurable)
  refine le_trans ?_ (hb.trans_eq hc.symm)
  apply lintegral_mono_ae
  filter_upwards [h₁.sub_ae h₂ hN] with ω hω
  exact le_of_eq (congrArg (fun x : ℝ => ‖x‖ₑ) hω.symm)

include hN in
lemma comp_same (h₁ : First N P α G₁) (h₂ : First N P α G₂)
    (he : ∀ᵐ z ∂intensity 2 α, ∀ᵐ ω ∂P, G₁ z (N ω) = G₂ z (N ω)) :
    ∀ᵐ ω ∂P, compInt G₁ (intensity 2 α) (N ω) = compInt G₂ (intensity 2 α) (N ω) := by
  have hi := (h₁.integrable hN).sub (h₂.integrable hN)
  have hc := comp_distance hN h₁ h₂
  have hz : (∫⁻ z, ∫⁻ ω, ‖G₁ z (N ω) - G₂ z (N ω)‖ₑ ∂P ∂intensity 2 α) = 0 := by
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (lintegral_zero_fun)
    filter_upwards [he] with z hz
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (lintegral_zero_fun)
    filter_upwards [hz] with ω hω
    simp [hω]
  rw [hz,mul_zero] at hc
  have hm := (lintegral_eq_zero_iff' hi.aestronglyMeasurable.eNorm).mp (le_zero_iff.mp hc)
  filter_upwards [hm] with ω hw
  exact sub_eq_zero.mp (eNorm_eq_zero.mp hw)

lemma pair_sub (h₁ : Pair α L₁) (h₂ : Pair α L₂) :
    Pair α fun z y => L₁ z y - L₂ z y :=
  ⟨h₁.meas.sub h₂.meas,fun z y hy => by simp [h₁.before _ _ hy,h₂.before _ _ hy],
    h₁.integ.sub h₂.integ⟩

include hN in
lemma double_sub (h₁ : Pair α L₁) (h₂ : Pair α L₂) :
    ∀ᵐ ω ∂P, double α (fun z y => L₁ z y - L₂ z y) (N ω) =
      double α L₁ (N ω) - double α L₂ (N ω) := by
  have he := comp_same hN ((pair_sub h₁ h₂).first hN) ((h₁.first hN).sub (h₂.first hN))
  suffices heq : ∀ᵐ z ∂intensity 2 α, ∀ᵐ ω ∂P, innerJump α (fun z y => L₁ z y - L₂ z y) z
      (N ω) = innerJump α L₁ z (N ω) - innerJump α L₂ z (N ω) by
    filter_upwards [he heq,(h₁.first hN).sub_ae (h₂.first hN) hN] with ω ha hb
    exact ha.trans hb
  filter_upwards [h₁.integ.prod_right_ae,h₂.integ.prod_right_ae] with z hz hz'
  have h := (First.const (h₁.row z) hz).sub_ae (First.const (h₂.row z) hz') hN
  filter_upwards [h,ae_finitize_eq hN] with ω hw heq
  simp only [innerJump,heq]
  exact hw


include hN in
lemma double_one (hL : Pair α L₁) :
    (∫⁻ ω, ‖double α L₁ (N ω)‖ₑ ∂P) ≤
      4 * ∫⁻ z, ∫⁻ y, ‖L₁ z y‖ₑ ∂intensity 2 α ∂intensity 2 α := by
  have h := hL.first hN
  have hm : Measurable (uncurry (fun z ω => ‖innerJump α L₁ z (N ω)‖ₑ)) :=
    (measurable_comp_kernel h.meas).eNorm
  refine le_trans (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    h.meas (by simp) h.pred) ?_
  rw [← lintegral_lintegral_swap hm.aemeasurable,show (4:ℝ≥0∞) = 2*2 by norm_num,
      mul_assoc]
  apply mul_le_mul' le_rfl
  rw [← lintegral_const_mul' _ _ (show (2:ℝ≥0∞) ≠ ∞ by simp)]
  apply lintegral_mono
  intro z
  have hb := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G:=fun y _ => L₁ z y) ((hL.row z).comp measurable_fst) (by simp) (fun _ _ _ _ => rfl)
  rw [lintegral_const,measure_univ,mul_one] at hb
  refine le_trans ?_ hb
  apply lintegral_mono_ae
  filter_upwards [ae_finitize_eq hN] with ω hω
  dsimp only [innerJump]
  rw [hω]
  exact le_rfl

include hN hα h₂ hβ ha hb hM hlim in
lemma lost_one (hδ : 0 < δ) :
    (∫ ω, |R D α β a b (N ω) - double α (kept D α β a b δ) (N ω)| ∂P) ≤
      4 * (phiMass D * M ^ 2 * (fluctScale α β ^ 2 / δ)) := by
  have h₁ := K_pair D hα h₂ hβ.le ha hb
  have h₂' := kept_pair D hα h₂ hβ ha hb δ
  have hl := pair_sub h₁ h₂'
  have h := (double_one hN hl).trans (mul_le_mul' le_rfl (lost_energy D hα h₂ hβ ha hM hlim hδ))
  have hp := phiMass_nn D
  have hi := (hl.first hN).integrable hN
  have he : (∫ ω, |R D α β a b (N ω) - double α (kept D α β a b δ) (N ω)| ∂P) =
      ∫ ω, |double α (lost D α β a b δ) (N ω)| ∂P := by
    apply integral_congr_ae
    filter_upwards [double_sub hN h₁ h₂'] with ω hω
    exact congrArg abs hω.symm
  rw [he, ← show (ENNReal.ofReal (4 * (phiMass D * M^2 * (fluctScale α β ^ 2 / δ)))).toReal =
      4 * (phiMass D * M^2 * (fluctScale α β ^ 2 / δ)) from ENNReal.toReal_ofReal (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  have hr := ENNReal.toReal_mono (by finiteness) h
  exact (integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable).trans_le hr

end NonlinearEW.Sharp.Expansion
