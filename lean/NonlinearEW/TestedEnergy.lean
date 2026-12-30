import NonlinearEW.PlanarPAM

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

variable {h : Space 2 → ℝ} {w : ℝ → ℝ≥0∞} {F : SpaceTime 2 → Env → ℝ}
  {B : ℝ≥0∞} {H : ℝ}

/-- Applying the terminal test before integrating over the marks removes
the short time singularity at the outermost heat kernel. -/
def testedLink (w : ℝ → ℝ≥0∞) (h : Space 2 → ℝ) (T : ℝ)
    (F : SpaceTime 2 → Env → ℝ) (z : Profile.Z) (n : Env) : ℝ :=
  if 0 < z.1 ∧ z.1 < T then
    (w z.2.2).toReal * evolve h (T-z.1) z.2.1 * F (z.1,z.2.1) n else 0

theorem tested_meas (hw : Measurable w) (hh : Measurable h)
    (hF : Measurable (uncurry F)) (T : ℝ) : Measurable (uncurry (testedLink w h T F)) := by
  have h₁ := (measurable_evolve hh).comp
    (show Measurable (fun v : Profile.Z × Env => (T-v.1.1,v.1.2.1)) by fun_prop)
  have h₂ := hF.comp
    (show Measurable (fun v : Profile.Z × Env => ((v.1.1,v.1.2.1),v.2)) by fun_prop)
  refine Measurable.ite ?_ ((hw.ennreal_toReal.comp
    (show Measurable (fun v : Profile.Z × Env => v.1.2.2) by fun_prop) |>.mul h₁).mul h₂)
    measurable_const
  exact (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))

theorem tested_pred (w : ℝ → ℝ≥0∞) (h : Space 2 → ℝ) (T : ℝ)
    (hp : ∀ r z n, r.1 ≤ z.1 → F r (n+Measure.dirac z) = F r n) :
    IsPredictableFun (testedLink w h T F) := by
  intro z v n hv
  simp only [testedLink,hp (z.1,z.2.1) v n hv]

theorem evolve_moment (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H)
    (hp : 1≤p) (hp₂ : p≤2) {t : ℝ} (ht : 0<t) :
    ∫⁻ y, ‖evolve h t y‖ₑ^p ≤ (∫⁻ y, ‖h y‖ₑ) * ENNReal.ofReal (1+H) := by
  have hH₀ := (norm_nonneg _).trans (hH 0)
  have hr : (∫⁻ y, ‖evolve h t y‖ₑ) ≤ ∫⁻ y, ‖h y‖ₑ := by
    obtain ⟨hi',he⟩ := evolve_contraction hh hi ht
    simpa only [ofReal_integral_norm_eq_lintegral_eNorm hi',
      ofReal_integral_norm_eq_lintegral_eNorm hi] using ENNReal.ofReal_le_ofReal he
  refine le_trans ?_ (mul_le_mul' hr le_rfl)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  let a := ‖evolve h t y‖ₑ
  have he : a ≤ ENNReal.ofReal (1+H) := by
    rw [show a = ENNReal.ofReal ‖evolve h t y‖ from (ofReal_norm _).symm]
    exact ENNReal.ofReal_le_ofReal ((evolve_bound hh hH ht y).trans (by linarith))
  rcases le_total a 1 with h₁|h₁
  · refine (ENNReal.rpow_le_self_of_le_one h₁ hp).trans ?_
    exact le_mul_of_one_le_right' (by rw [← ENNReal.ofReal_one]; gcongr; linarith)
  · refine (ENNReal.rpow_le_rpow_of_exponent_le h₁ hp₂).trans ?_
    rw [ENNReal.rpow_two, sq]
    exact mul_le_mul' le_rfl he


omit [IsSFiniteKernel N] in
theorem tested_energy (hw : Measurable w) (hh : Measurable h) (hi : Integrable h)
    (hH : ∀ x, ‖h x‖ ≤ H) (hF : Measurable (uncurry F))
    (hp : 1≤p) (hp₂ : p≤2) (hB : B ≠ ∞)
    (hpre : ∀ r : SpaceTime 2, 0≤r.1 → r.1≤T → (∫⁻ ω, ‖F r (N ω)‖ₑ^p ∂P) ≤ B) :
    ∫⁻ ω, ∫⁻ z, ‖testedLink w h T F z (N ω)‖ₑ ^ p ∂intensity 2 α ∂P ≤
      (∫⁻ z, w z ^ p ∂levyMeasure α) *
        (ENNReal.ofReal T * ((∫⁻ y, ‖h y‖ₑ) * ENNReal.ofReal (1+H)) * B) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hj := ((measurable_comp_kernel (N:=N) (tested_meas hw hh hF T)).comp
    measurable_swap).eNorm.pow_const p
  have hf : Measurable (fun r : SpaceTime 2 × Ω => F r.1 (N r.2)) :=
    hF.comp (measurable_fst.prodMk (N.measurable.comp measurable_snd))
  let D := fun r : SpaceTime 2 => ∫⁻ ω, ‖F r (N ω)‖ₑ ^ p ∂P
  have hm : Measurable D := (hf.eNorm.pow_const p).lintegral_prod_right'
  let K := fun r : SpaceTime 2 => ‖evolve h (T-r.1) r.2‖ₑ ^ p * D r
  have hK : Measurable K :=
    (((measurable_evolve hh).comp (show Measurable
      (fun r : SpaceTime 2 => (T-r.1,r.2)) by fun_prop)).eNorm.pow_const p).mul hm
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine le_trans ?_ ((lintegral_intensity (ν:=levyMeasure α) (lam:=volume)
    (fun z => w z^p) 0 (hw.pow_const p) hK T).trans_le ?_)
  · apply lintegral_mono
    intro z
    have hsec : Measurable (fun ω => ‖F (z.1,z.2.1) (N ω)‖ₑ ^ p) :=
      (hf.eNorm.pow_const p).comp (measurable_const.prodMk measurable_id)
    by_cases ht : 0 < z.1 ∧ z.1 < T
    · simp only [testedLink, ite_eq_left ht, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
        lintegral_const_mul _ hsec, K, D, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow
        (by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
        hp₀.le) le_rfl) le_rfl
    · simp [testedLink,ht,ENNReal.zero_rpow_of_pos hp₀]
  · refine mul_le_mul' le_rfl ?_
    rw [mul_assoc, ← sub_zero T, ← Real.volume_Ioo, mul_comm (volume _), ← setLIntegral_const]
    simp only [sub_zero]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    refine le_trans ?_ (mul_le_mul' (evolve_moment hh hi hH hp hp₂ (sub_pos.mpr hs.2)) le_rfl)
    rw [← lintegral_mul_const' _ _ hB]
    exact lintegral_mono fun y => mul_le_mul' le_rfl (hpre (s,y) hs.1.le hs.2.le)

end White
end NonlinearEW
