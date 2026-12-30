import NonlinearEW.SharpSecondPair

/-!
# Insertion in the ordered integral without second moments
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

variable {L : Z → Z → ℝ}
namespace Pair

private lemma abs_meas (hL : Pair α L) :
    Measurable fun v : Z × Ω => ∫⁻ u, ‖L v.1 u‖ₑ ∂N v.2 := by
  let κ : Kernel (Z × Ω) Z := N.comap (@Prod.snd Z Ω) measurable_snd
  have h : Measurable (fun p : (Z × Ω) × Z => ‖L p.1.1 p.2‖ₑ) :=
    hL.meas.eNorm.comp (measurable_fst.fst.prodMk measurable_snd)
  exact h.lintegral_kernel_prod_right' (κ:=κ)

omit [IsSFiniteKernel N] in
private lemma abs_mean (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α)) (z : Z) :
    (∫⁻ ω, ∫⁻ u, ‖L z u‖ₑ ∂N ω ∂P) = ∫⁻ u, ‖L z u‖ₑ ∂intensity 2 α := by
  rw [hN.mecke (fun u _ => ‖L z u‖ₑ) ((hL.row z).eNorm.comp measurable_fst)
    ((hL.row z).eNorm.comp measurable_fst)]
  simp

/-- Absolute integrability of all the needed rows at the random outer
points as well as at intensity-a.e. deterministic points. -/
theorem rows (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, (∀ᵐ z ∂N ω, Integrable (L z) (N ω)) ∧
      (∀ᵐ z ∂intensity 2 α, Integrable (L z) (N ω)) := by
  let G := fun z (n : Env) => ∫⁻ u, ‖L z u‖ₑ ∂n
  have hm : Measurable fun v : Z × Ω => G v.1 (N v.2) := hL.abs_meas
  have he (z : Z) (n : Env) : G z (n + Measure.dirac z) = G z n := by
    simp only [G,lintegral_add_measure,lintegral_dirac,hL.before z z le_rfl,eNorm_zero,add_zero]
  have hi := hL.integ.hasFiniteIntegral
  change (∫⁻ u, ‖uncurry L u‖ₑ ∂(intensity 2 α).prod (intensity 2 α)) < ∞ at hi
  rw [lintegral_prod _ hL.meas.eNorm.aemeasurable] at hi
  have hμ : (∫⁻ z, ∫⁻ ω, G z (N ω) ∂P ∂intensity 2 α) < ∞ := by
    simp only [G,hL.abs_mean hN]
    exact hi
  have h₁ : (∫⁻ ω, ∫⁻ z, G z (N ω) ∂N ω ∂P) < ∞ := by
    rw [hN.mecke G hm (by simp_rw [he]; exact hm)]
    simp_rw [he]
    exact hμ
  have h₂ : (∫⁻ ω, ∫⁻ z, G z (N ω) ∂intensity 2 α ∂P) < ∞ := by
    rw [← lintegral_lintegral_swap (f:=fun z ω => G z (N ω)) hm.aemeasurable]
    exact hμ
  have hm' : Measurable (uncurry (fun ω z => G z (N ω))) := by
    change Measurable (fun v : Ω × Z => G v.2 (N v.1))
    simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap] using hm.comp measurable_swap
  have hm₁ : Measurable (fun ω => ∫⁻ z, G z (N ω) ∂N ω) :=
    hm'.lintegral_kernel_prod_right (κ:=N)
  have hm₂ : Measurable (fun ω => ∫⁻ z, G z (N ω) ∂intensity 2 α) :=
    hm'.lintegral_prod_right (ν:=intensity 2 α)
  filter_upwards [ae_lt_top hm₁ h₁.ne,ae_lt_top hm₂ h₂.ne] with ω hi₁ hi₂
  have hω' := hm.comp (show Measurable fun z : Z => (z,ω) from measurable_id.prodMk measurable_const)
  have hω : Measurable fun z => G z (N ω) := hω'
  have hpre (z : Z) (h : G z (N ω) < ∞) : Integrable (L z) (N ω) :=
    ⟨(hL.row z).aestronglyMeasurable,h⟩
  exact ⟨(ae_lt_top hω hi₁.ne).mono hpre,(ae_lt_top hω hi₂.ne).mono hpre⟩

private lemma insert_path (hL : Pair α L) {n : Env} (y : Z)
    (hf : finitize (intensity 2 α) n = n)
    (hf' : finitize (intensity 2 α) (n + Measure.dirac y) = n + Measure.dirac y)
    (hi₁ : ∀ᵐ z ∂n, Integrable (L z) n)
    (hi₂ : ∀ᵐ z ∂intensity 2 α, Integrable (L z) n)
    (hcol : Integrable (fun z => L z y) (intensity 2 α))
    (hcol' : Integrable (fun z => L z y) n)
    (h₁ : Integrable (fun z => innerJump α L z n) n)
    (h₂ : Integrable (fun z => innerJump α L z n) (intensity 2 α)) :
    double α L (n + Measure.dirac y) = double α L n +
      (single α (L y) n + single α (fun z => L z y) n) := by
  have he (z) (hz : Integrable (L z) n) :
      innerJump α L z (n + Measure.dirac y) = innerJump α L z n + L z y := by
    simp only [innerJump,hf,hf',single,compInt]
    rw [integral_add_measure hz (integrable_dirac (a:=y) (by simp)),integral_dirac]
    ring
  have he₁ : (fun z => innerJump α L z (n+Measure.dirac y)) =ᵐ[n]
      fun z => innerJump α L z n + L z y := hi₁.mono he
  have he₂ : (fun z => innerJump α L z (n+Measure.dirac y)) =ᵐ[intensity 2 α]
      fun z => innerJump α L z n + L z y := hi₂.mono he
  have hy : innerJump α L y (n + Measure.dirac y) = single α (L y) n := by
    rw [inner_pred α hL.before y y n le_rfl,innerJump,hf]
  have hi := (h₁.add hcol').congr he₁.symm
  unfold double compInt
  rw [integral_add_measure hi (integrable_dirac (a:=y) (by simp)),integral_dirac,hy,
    integral_congr_ae he₁,integral_congr_ae he₂,integral_add h₁ hcol',integral_add h₂ hcol]
  simp only [single,compInt]
  ring

theorem insert (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α)) (y : Z)
    (hcol : Integrable (fun z => L z y) (intensity 2 α)) :
    ∀ᵐ ω ∂P, double α L (N ω + Measure.dirac y) = double α L (N ω) +
      (single α (L y) (N ω) + single α (fun z => L z y) (N ω)) := by
  filter_upwards [ae_finitize_eq hN,finitize_insert hN,hL.rows hN,
    ae_integrable_deterministic hN (hL.col y) hcol,(hL.first hN).ae_integrable hN]
      with ω hf hf' hr hc hi
  exact hL.insert_path y hf (hf' y) hr.1 hr.2 hcol hc hi.1 hi.2

end Pair

end NonlinearEW.Sharp
