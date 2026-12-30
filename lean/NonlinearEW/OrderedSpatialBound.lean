import NonlinearEW.OrderedSpatialFubini

/-!
# Transferring first-moment errors to signed spatial tests

The pointwise error is weighted by the harmonic mean and integrated.
Only measurability, the pointwise estimates and finite test mass are
used. This applies to both finite cutoff and limiting fields.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}
variable {φ : (Fin d → ℝ) → ℝ}
variable {U V : (Fin d → ℝ) → Ω → ℝ} {C : ℝ≥0∞}

lemma tested_product_bound (hm : Measurable (uncurry U)) (hφ : Measurable φ)
    (hc : C ≠ ∞) (hb : ∀ x, (∫⁻ ω, ‖U x ω‖ₑ ∂P) ≤ g (t,x) * C) :
    (∫⁻ u, ‖φ u.1 * U u.1 u.2‖ₑ ∂volume.prod P) ≤ testMass g t φ * C := by
  have hme : Measurable (fun u : (Fin d → ℝ) × Ω => ‖φ u.1 * U u.1 u.2‖ₑ) :=
    ((hφ.comp measurable_fst).mul hm).eNorm
  rw [lintegral_prod _ hme.aemeasurable,testMass,← lintegral_mul_const' _ _ hc]
  apply lintegral_mono
  intro x
  simp only [eNorm_mul]
  rw [lintegral_const_mul' _ _ (by finiteness),mul_assoc]
  exact mul_le_mul' le_rfl (hb x)

lemma tested_product_integrable (hm : Measurable (uncurry U)) (hφ : Measurable φ)
    (hf : testMass g t φ ≠ ∞) (hc : C ≠ ∞)
    (hb : ∀ x, (∫⁻ ω, ‖U x ω‖ₑ ∂P) ≤ g (t,x) * C) :
    Integrable (uncurry fun x ω => φ x * U x ω) (volume.prod P) :=
  ⟨((hφ.comp measurable_fst).mul hm).aestronglyMeasurable,
    (tested_product_bound hm hφ hc hb).trans_lt (ENNReal.mul_ne_top hf hc).lt_top⟩

theorem tested_pair_bound (hu : Measurable (uncurry U)) (hv : Measurable (uncurry V))
    (hφ : Measurable φ) (hf : testMass g t φ ≠ ∞) (hc : C ≠ ∞)
    (h₁ : ∀ x, (∫⁻ ω, ‖V x ω‖ₑ ∂P) ≤ g (t,x))
    (hb : ∀ x, (∫⁻ ω, ‖U x ω - V x ω‖ₑ ∂P) ≤ g (t,x) * C) :
    (∫⁻ ω, ‖(∫ x, φ x * U x ω) - (∫ x, φ x * V x ω)‖ₑ ∂P) ≤ testMass g t φ * C := by
  let f := fun x ω => U x ω - V x ω
  have hm : Measurable (uncurry f) := hu.sub hv
  have he := tested_product_integrable hm hφ hf hc hb
  have hj := tested_product_integrable (P:=P) hv hφ hf ENNReal.one_ne_top (fun x => by simpa using h₁ x)
  have hk : Measurable (fun u : (Fin d → ℝ) × Ω => ‖φ u.1 * f u.1 u.2‖ₑ) :=
    ((hφ.comp measurable_fst).mul hm).eNorm
  refine le_trans ?_ (tested_product_bound hm hφ hc hb)
  rw [lintegral_prod_symm _ hk.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [he.prod_left_ae,hj.prod_left_ae] with ω hi hl
  have hd : (∫ x, φ x * f x ω) + (∫ x, φ x * V x ω) = ∫ x, φ x * U x ω := by
    refine (integral_add hi hl).symm.trans (integral_congr_ae ?_)
    filter_upwards with x
    simp only [uncurry,f,mul_sub,sub_add_cancel]
  rw [← hd,add_sub_cancel_right]
  exact eNorm_integral_le_lintegral_eNorm _

def testedSol (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (c t : ℝ)
    (φ : (Fin d → ℝ) → ℝ) (m : Env (Fin d → ℝ)) :=
  ∫ x, φ x * (sol heat w s g c m (t,x)).toReal

theorem HeatData.testedSol_meas (h : HeatData α w s g c) (t : ℝ) (hφ : Measurable φ) :
    Measurable (fun ω => testedSol w s g c t φ (N ω)) := by
  have hm : Measurable (fun u : (Fin d → ℝ) × Ω =>
      φ u.1 * (sol heat w s g c (N u.2) (t,u.1)).toReal) :=
    (hφ.comp measurable_fst).mul (((measurable_sol_kernel heat w s g measurable_heat
      h.meas h.harmonic.measurable c N).comp
        (((measurable_const (a:=t)).prodMk measurable_fst).prodMk measurable_snd)).ennreal_toReal)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

attribute [local irreducible] masked maskedSpatial

theorem HeatData.spatial_bound (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hχ : Mask χ) (h₀ : χ 0 0 = 1)
    (ht : s ≤ t) (hφ : Measurable φ) (hf : testMass g t φ ≠ ∞) (hc : C ≠ ∞)
    (hb : ∀ x, defect α w s g χ (t,x) ≤ g (t,x) * C) :
    (∫⁻ ω, ‖maskedSpatial α w s g χ t φ (N ω) - testedSol w s g c t φ (N ω)‖ₑ ∂P) ≤
      testMass g t φ * C := by
  let U := fun x ω => masked α w s g χ (t,x) (N ω)
  let V := fun x ω => (sol heat w s g c (N ω) (t,x)).toReal
  have hu : Measurable (uncurry U) :=
    (measurable_masked h.meas h.harmonic.measurable s α hχ).comp
      (((measurable_const (a:=t)).prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))
  have hv : Measurable (uncurry V) :=
    ((measurable_sol_kernel heat w s g measurable_heat h.meas h.harmonic.measurable c N).comp
      (((measurable_const (a:=t)).prodMk measurable_fst).prodMk measurable_snd)).ennreal_toReal
  have h₁ (x) : (∫⁻ ω, ‖V x ω‖ₑ ∂P) ≤ g (t,x) := by
    rw [← h.profile_first hN (t,x) ht]
    apply lintegral_mono_ae
    filter_upwards [ae_finitize_eq hN] with ω he
    simp only [V,profileVersion,he,le_refl]
  refine le_trans (lintegral_mono_ae ?_) (tested_pair_bound hu hv hφ hf hc h₁
    (fun x => (h.masked_sol_bound hN hχ h₀ (t,x) ht).trans (hb x)))
  filter_upwards [h.maskedSpatial_fubini hN hχ ht hφ hf] with ω he
  rw [he]
  exact le_rfl

end NonlinearEW.Ordered
