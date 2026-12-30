import NonlinearEW.PAMData

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-- Product integrability in a Poisson environment follows from deterministic
integrability against the intensity. -/
theorem campbell_prod {F : Space 2 × Atom (Space 2) → ℝ}
    (hN : SatisfiesMecke N P (intensity 2 α)) (hm : Measurable F)
    (hi : Integrable F (volume.prod (intensity 2 α))) :
    ∀ᵐ ω ∂P, Integrable F (volume.prod (N ω)) := by
  let J := fun z => ∫⁻ x, ‖F (x,z)‖ₑ
  have hj : Measurable J := hm.eNorm.lintegral_prod_left'
  have he := hN.mecke (fun z _ => J z) (hj.comp measurable_fst) (hj.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at he
  have hfin : ∫⁻ ω, ∫⁻ z, J z ∂N ω ∂P < ∞ := by
    rw [he]
    have h := hi.2
    rw [HasFiniteIntegral,lintegral_prod_symm _ hm.eNorm.aemeasurable] at h
    exact h
  filter_upwards [ae_lt_top (hj.lintegral_kernel (κ:=N)) hfin.ne] with ω hω
  exact ⟨hm.aestronglyMeasurable, (lintegral_prod_symm _ hm.eNorm.aemeasurable).trans_lt hω⟩

theorem spatial_bound {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {F : Space 2 × X → ℝ} (hm : Measurable F) {g : Space 2 → ℝ}
    (hi : Integrable g) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ x, (∫⁻ z, ‖F (x,z)‖ₑ ∂ν) ≤ ‖g x‖ₑ * c) :
    Integrable F (volume.prod ν) ∧
    (∫⁻ z, ‖∫ x, F (x,z)‖ₑ ∂ν) ≤ (∫⁻ x, ‖g x‖ₑ) * c := by
  have h1 : ∫⁻ u, ‖F u‖ₑ ∂volume.prod ν ≤ (∫⁻ x, ‖g x‖ₑ) * c := by
    rw [lintegral_prod _ hm.eNorm.aemeasurable, ← lintegral_mul_const' _ _ hc]
    exact lintegral_mono h
  refine ⟨⟨hm.aestronglyMeasurable, h1.trans_lt (ENNReal.mul_lt_top hi.2
    (lt_top_iff_ne_top.mpr hc))⟩, le_trans ?_ h1⟩
  rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
  exact lintegral_mono (fun z => eNorm_integral_le_lintegral_eNorm _)

theorem spatial_difference {F G : Space 2 × Ω → ℝ} (hm : Measurable F) (hn : Measurable G)
    (hi : ∀ᵐ ω ∂P, Integrable (fun x => G (x,ω)))
    {g : Space 2 → ℝ} (hg : Integrable g) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ x, (∫⁻ ω, ‖F (x,ω) - G (x,ω)‖ₑ ∂P) ≤ ‖g x‖ₑ * c) :
    (∫⁻ ω, ‖(∫ x, F (x,ω)) - ∫ x, G (x,ω)‖ₑ ∂P) ≤ (∫⁻ x, ‖g x‖ₑ) * c := by
  obtain ⟨hi',hb⟩ := spatial_bound (hm.sub hn) hg hc h
  refine le_trans (lintegral_mono_ae ?_) hb
  filter_upwards [hi'.prod_left_ae,hi] with ω i₁ i₂
  have iF : Integrable (fun x => F (x,ω)) := by
    exact (i₁.add i₂).congr (ae_of_all _ (fun x => sub_add_cancel (F (x,ω)) (G (x,ω))))
  dsimp only [Pi.sub_apply]
  rw [integral_sub iF i₂]

end White
end NonlinearEW
