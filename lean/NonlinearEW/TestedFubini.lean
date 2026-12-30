import NonlinearEW.TestedEnergy

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

variable {h : Space 2 → ℝ} {w : ℝ → ℝ≥0∞} {F : SpaceTime 2 → Env → ℝ}
  {B : ℝ≥0∞} {H : ℝ}

def spatialLink (w : ℝ → ℝ≥0∞) (h : Space 2 → ℝ) (T : ℝ)
    (F : SpaceTime 2 → Env → ℝ) (n : Env) (q : Space 2 × Profile.Z) :=
  h q.1 * fieldLink w 0 (T,q.1) F q.2 n

theorem spatialLink_meas (hw : Measurable w) (hh : Measurable h)
    (hF : Measurable (uncurry F)) (n : Env) (T : ℝ) :
    Measurable (spatialLink w h T F n) := by
  have hm := (measurable_link heat _ 0 measurable_heat hw).comp
    (show Measurable (fun p : Space 2 × Profile.Z => ((T,p.1),p.2)) by fun_prop)
  have he := hF.comp
    (show Measurable (fun p : Space 2 × Profile.Z => ((p.2.1,p.2.2.1),n)) by fun_prop)
  exact (hh.comp measurable_fst).mul (hm.ennreal_toReal.mul he)

theorem spatialLink_int (w : ℝ → ℝ≥0∞) (T : ℝ) (h : Space 2 → ℝ) (F : SpaceTime 2 → Env → ℝ)
    (n : Env) (z : Profile.Z) :
    ∫ x, spatialLink w h T F n (x,z) = testedLink w h T F z n := by
  by_cases hs : 0 < z.1 ∧ z.1 < T
  · simp only [spatialLink,fieldLink,link,ite_eq_left hs,ENNReal.toReal_mul, testedLink,evolve]
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [density_symm (T-z.1) z.2.1 x]
    unfold density
    ring
  · simp [spatialLink,fieldLink,link,hs,testedLink]

theorem spatialLink_push (w : ℝ → ℝ≥0∞) {ν : Env} [SFinite ν]
    (n : Env) (hi : Integrable (spatialLink w h T F n) (volume.prod ν)) :
    (∫ x, h x * ∫ z, fieldLink w 0 (T,x) F z n ∂ν) =
      ∫ z, testedLink w h T F z n ∂ν := by
  simp_rw [← integral_const_mul]
  change (∫ x, ∫ z, spatialLink w h T F n (x,z) ∂ν) = _
  rw [integral_integral_swap (f:=fun x z => spatialLink w h T F n (x,z)) hi]
  simp_rw [spatialLink_int]

theorem spatialLink_integrable {ν : Env} [SFinite ν]
    (hw : Measurable w) (hh : Measurable h) (hH : ∀ x, ‖h x‖ ≤ H)
    (hF : Measurable (uncurry F)) (n : Env)
    (hi : Integrable (fun z => testedLink w (fun x => |h x|) T
      (fun r m => |F r m|) z n) ν) :
    Integrable (spatialLink w h T F n) (volume.prod ν) := by
  rw [integrable_prod_iff' (spatialLink_meas hw hh hF n T).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun z => ?_, ?_⟩
  · by_cases hs : 0 < z.1 ∧ z.1 < T
    · have hh' := (int_density (sub_pos.mpr hs.2) z.2.1).mul_bdd hh.aestronglyMeasurable
        (ae_of_all _ hH)
      refine ((hh'.mul_const (w z.2.2).toReal).mul_const (F (z.1,z.2.1) n)).congr
        (ae_of_all _ (fun x => ?_))
      simp only [spatialLink,fieldLink,link,ite_eq_left hs,ENNReal.toReal_mul]
      rw [density_symm (T-z.1) z.2.1 x]
      unfold density
      ring
    · simp [spatialLink,fieldLink,link,hs]
  · refine hi.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← spatialLink_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [spatialLink,fieldLink,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]


omit [IsSFiniteKernel N] in
theorem tested_int (hw : Measurable w) (hm : (∫⁻ z, w z ∂levyMeasure α) ≠ ∞)
    (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H)
    (hF : Measurable (uncurry F)) (hB : B ≠ ∞)
    (hpre : ∀ r : SpaceTime 2, 0≤r.1 → r.1≤T → (∫⁻ ω, ‖F r (N ω)‖ₑ ∂P) ≤ B) :
    (∫⁻ ω, ∫⁻ z, ‖testedLink w h T F z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ := by
  have he := tested_energy (p:=1) (α:=α) hw hh hi hH hF le_rfl (by norm_num) hB
    (N:=N) (P:=P) (T:=T) (by simpa only [ENNReal.rpow_one] using hpre)
  simp only [ENNReal.rpow_one] at he
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hm (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hi.2.ne
      ENNReal.ofReal_ne_top)) hB)) he

/-- Stochastic Fubini in a mark band for any predictable configuration field
with a bounded first absolute moment. -/
theorem tested_fubini (hN : SatisfiesMecke N P (intensity 2 α))
    (hw : Measurable w) (hm : (∫⁻ z, w z ∂levyMeasure α) ≠ ∞)
    (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H)
    (hF : Measurable (uncurry F)) (hB : B ≠ ∞)
    (hpred : ∀ r z n, r.1 ≤ z.1 → F r (n+Measure.dirac z) = F r n)
    (hpre : ∀ r : SpaceTime 2, 0≤r.1 → r.1≤T → (∫⁻ ω, ‖F r (N ω)‖ₑ ∂P) ≤ B) :
    ∀ᵐ ω ∂P, Integrable (fun x => h x * compInt (fieldLink w 0 (T,x) F)
        (intensity 2 α) (N ω)) ∧
      ∫ x, h x * compInt (fieldLink w 0 (T,x) F) (intensity 2 α) (N ω) =
        compInt (testedLink w h T F) (intensity 2 α) (N ω) := by
  let D := fun r m => |F r m|
  have hD : Measurable (uncurry D) := hF.norm
  have h1 := tested_int (F:=D) hw hm hh.norm hi.abs
    (H:=H) (fun x => by simpa using hH x) hD hB (T:=T) (P:=P) (N:=N)
    (fun r hr ht => by simpa [D, Real.eNorm_eq_ofReal_abs] using hpre r hr ht)
  have h2 := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ)
    (tested_meas hw hh.norm hD T) (by simp)
    (tested_pred _ _ _ (fun r z n hr => congrArg abs (hpred r z n hr))) h1
  filter_upwards [h2] with ω ho
  have h3 := spatialLink_integrable hw hh hH hF (N ω) ho.1
  have h4 := spatialLink_integrable hw hh hH hF (N ω) ho.2
  have hm₁ : Integrable (fun x => h x * ∫ z, fieldLink w 0 (T,x) F z (N ω) ∂N ω) := by
    simp_rw [← integral_const_mul]; exact h3.integral_prod_left
  have hm₂ : Integrable (fun x => h x * ∫ z, fieldLink w 0 (T,x) F z (N ω) ∂intensity 2 α) := by
    simp_rw [← integral_const_mul]; exact h4.integral_prod_left
  simp only [compInt,mul_sub]
  exact ⟨hm₁.sub hm₂, by rw [integral_sub hm₁ hm₂,
    spatialLink_push w _ h3, spatialLink_push w _ h4]⟩

end White
end NonlinearEW
