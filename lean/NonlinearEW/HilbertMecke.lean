import NonlinearEW.SteinMarks

/-!
# The Hilbert-valued Mecke isometry

For measurable, integrable deterministic functions the compensated Poisson integral is
a difference of Bochner integrals. The second moment identity below requires only
square integrability in addition. In particular the functions need no pointwise bound
and the intensity can have infinite mass.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom A)} [IsSFiniteKernel N] {μ : Measure (Atom A)} [SigmaFinite μ]
  {f : Atom A → H}

def centered (f : Atom A → H) (μ m : Measure (Atom A)) : H :=
  (∫ z, f z ∂m) - ∫ z, f z ∂μ

omit [CompleteSpace H] [SigmaFinite μ] [IsSFiniteKernel N] in
lemma measurable_centered (hm : Measurable f) :
    Measurable (fun ω => centered f μ (N ω)) :=
  (hm.stronglyMeasurable.integral_kernel (κ := N)).measurable.sub_const _

omit [CompleteSpace H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
  [IsSFiniteKernel N] [SigmaFinite μ] in
lemma campbell (hN : SatisfiesMecke N P μ) (hm : Measurable f) :
    (∫⁻ ω, ∫⁻ z, ‖f z‖ₑ ∂N ω ∂P) = ∫⁻ z, ‖f z‖ₑ ∂μ := by
  have h := hN.mecke (fun z _ => ‖f z‖ₑ) (hm.eNorm.comp measurable_fst)
    (hm.eNorm.comp measurable_fst)
  simpa using h

omit [CompleteSpace H] [InnerProductSpace ℝ H] [IsSFiniteKernel N] [SigmaFinite μ] in
lemma sample_integrable (hN : SatisfiesMecke N P μ) (hm : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ ω ∂P, Integrable f (N ω) :=
  (ae_lt_top (hm.eNorm.lintegral_kernel (κ := N)) ((campbell hN hm).trans_ne hi.2.ne)).mono
    (fun _ hω => ⟨hm.aestronglyMeasurable,hω⟩)

omit [CompleteSpace H] [SecondCountableTopology H] [IsSFiniteKernel N] [SigmaFinite μ] in
lemma centered_lintegral_le (hN : SatisfiesMecke N P μ) (hm : Measurable f) :
    (∫⁻ ω, ‖centered f μ (N ω)‖ₑ ∂P) ≤ 2 * ∫⁻ z, ‖f z‖ₑ ∂μ := by
  refine le_trans (lintegral_mono fun ω => eNorm_sub_le.trans (add_le_add
    (eNorm_integral_le_lintegral_eNorm (μ := N ω) f)
    (eNorm_integral_le_lintegral_eNorm (μ := μ) f))) ?_
  rw [lintegral_add_left (hm.eNorm.lintegral_kernel (κ := N)), campbell hN hm,
    lintegral_const, measure_univ, mul_one, two_mul]

omit [CompleteSpace H] [IsSFiniteKernel N] [SigmaFinite μ] in
lemma centered_integrable (hN : SatisfiesMecke N P μ) (hm : Measurable f) (hi : Integrable f μ) :
    Integrable (fun ω => centered f μ (N ω)) P :=
  ⟨(measurable_centered hm).aestronglyMeasurable, (centered_lintegral_le hN hm).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hi.2)⟩

omit [CompleteSpace H] [IsSFiniteKernel N] [SigmaFinite μ] in
lemma centered_l1_le (hN : SatisfiesMecke N P μ) (hm : Measurable f) (hi : Integrable f μ) :
    (∫ ω, ‖centered f μ (N ω)‖ ∂P) ≤ 2 * ∫ z, ‖f z‖ ∂μ := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_norm_eq_lintegral_eNorm (centered_integrable hN hm hi),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ofReal_integral_norm_eq_lintegral_eNorm hi]
  exact centered_lintegral_le hN hm

omit [SigmaFinite μ] [IsSFiniteKernel N] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
lemma centered_add_dirac [MeasurableSingletonClass A] {m : Measure (Atom A)} (hi : Integrable f m) (z : Atom A) :
    centered f μ (m + Measure.dirac z) = centered f μ m + f z := by
  unfold centered
  rw [integral_add_measure hi (integrable_dirac (by finiteness)), integral_dirac]
  abel

set_option maxHeartbeats 450000 in
/-- Exact isometry, including integrability of the claimed second moment. -/
theorem centered_isometry [MeasurableSingletonClass A] (hN : SatisfiesMecke N P μ) (hm : Measurable f)
    (hi : Integrable f μ) (hs : Integrable (fun z => ‖f z‖^2) μ) :
    Integrable (fun ω => ‖centered f μ (N ω)‖^2) P ∧
    (∫ ω, ‖centered f μ (N ω)‖^2 ∂P) = ∫ z, ‖f z‖^2 ∂μ := by
  let Y (ω : Ω) := centered f μ (N ω)
  let G (z : Atom A) (m : Measure (Atom A)) := ⟪centered f μ m, f z⟫
  have hY : Measurable Y := measurable_centered hm
  have iY : Integrable Y P := centered_integrable hN hm hi
  have h₁ : Measurable (fun u : Atom A × Ω => G u.1 (N u.2)) :=
    continuous_inner.measurable.comp ((hY.comp measurable_snd).prodMk (hm.comp measurable_fst))
  have h₂ : Measurable (fun u : Atom A × Ω => G u.1 (N u.2+Measure.dirac u.1)) := by
    let M := N.comap (@Prod.snd (Atom A) Ω) measurable_snd +
      Kernel.deterministic (@Prod.fst (Atom A) Ω) measurable_fst
    have hk (u : Atom A × Ω) : M u = N u.2 + Measure.dirac u.1 := by
      rw [show M = _ from rfl, add_apply, Kernel.comap_apply, Kernel.deterministic_apply]
    have hx := measurable_centered (μ := μ) (N := M) hm
    simp only [hk] at hx
    exact continuous_inner.measurable.comp (hx.prodMk (hm.comp measurable_fst))
  have e (z : Atom A) : ∀ᵐ ω ∂P, G z (N ω + Measure.dirac z) = ⟪Y ω, f z⟫ + ‖f z‖^2 := by
    filter_upwards [sample_integrable hN hm hi] with ω hw
    unfold G
    rw [centered_add_dirac hw, inner_add_left, real_inner_self_eq_norm_sq]
  have hc : Integrable (fun u : Atom A × Ω => ⟪Y u.2, f u.1⟫) (μ.prod P) := by
    refine (hi.norm.mul_prod iY.norm).mono' h₁.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  have hint : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂N ω ∂P) ≠ ∞ := by
    rw [hN.mecke (fun z m => ‖G z m‖ₑ) h₁.eNorm h₂.eNorm]
    let F := fun u : Atom A × Ω => ⟪Y u.2, f u.1⟫ + ‖f u.1‖^2
    have hF : Integrable F (μ.prod P) := hc.add (hs.comp_fst P)
    refine Eq.trans_ne ?_ hF.2.ne
    change _ = (∫⁻ u, ‖F u‖ₑ ∂μ.prod P)
    rw [lintegral_prod _ hF.aestronglyMeasurable.eNorm]
    exact lintegral_congr_ae (ae_of_all _ fun z => lintegral_congr_ae
      ((e z).mono fun ω he => congrArg (fun a : ℝ => ‖a‖ₑ) he))
  have hL := integrable_integral_kernel (Q := P) (κ := N)
    (f := fun ω z => G z (N ω)) (h₁.comp measurable_swap) hint
  have hR : Integrable (fun ω => ∫ z, ⟪Y ω, f z⟫ ∂μ) P := hc.integral_prod_right
  have hsq : (fun ω => ‖Y ω‖^2) =ᵐ[P]
      ((fun ω => ∫ z, G z (N ω) ∂N ω) - (fun ω => ∫ z, ⟪Y ω, f z⟫ ∂μ)) := by
    filter_upwards [sample_integrable hN hm hi] with ω hw
    change ‖Y ω‖^2 = (∫ z, ⟪Y ω, f z⟫ ∂N ω) - ∫ z, ⟪Y ω, f z⟫ ∂μ
    rw [integral_inner hw, integral_inner hi, ← inner_sub_right, ← real_inner_self_eq_norm_sq]
    rfl
  refine ⟨(hL.sub hR).congr hsq.symm, ?_⟩
  have he := integral_integral_mecke (F := G) (meckeOn_of_satisfiesMecke hN univ)
    h₁ h₂ (by simp) hint
  rw [integral_congr_ae hsq]
  simp only [Pi.sub_apply]
  rw [integral_sub hL hR, he]
  have h_add (z : Atom A) : (∫ ω, G z (N ω + Measure.dirac z) ∂P) =
      (∫ ω, ⟪Y ω, f z⟫ ∂P) + ‖f z‖^2 := by
    rw [integral_congr_ae (e z), integral_add (iY.inner_const (𝕜 := ℝ) (f z)) (integrable_const (‖f z‖^2))]
    simp
  simp_rw [h_add]
  rw [integral_add hc.integral_prod_left hs, integral_integral_swap hc]
  exact add_sub_cancel_left _ _

omit [CompleteSpace H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma l1_le_sqrt {X : Ω → H} (hi : Integrable X P) (hs : Integrable (fun ω => ‖X ω‖^2) P) :
    (∫ ω, ‖X ω‖ ∂P) ≤ Real.sqrt (∫ ω, ‖X ω‖^2 ∂P) := by
  let a := ∫ ω, ‖X ω‖ ∂P
  have h : (∫ ω, 2*a*‖X ω‖ ∂P) ≤ ∫ ω, (‖X ω‖^2 + a^2) ∂P :=
    integral_mono (hi.norm.const_mul _) (hs.add (integrable_const _))
      (fun ω => by dsimp; nlinarith [sq_nonneg (‖X ω‖ - a)])
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_const,
    probReal_univ,one_smul] at h
  apply Real.le_sqrt_of_sq_le
  unfold a at h
  nlinarith

end NonlinearEW.Hilbert
