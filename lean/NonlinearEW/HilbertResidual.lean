import NonlinearEW.HilbertUniform
import NonlinearEW.HilbertCut
import NonlinearEW.TestedBand

/-!
# Predictable multiplication of deterministic Hilbert kernels

A predictable scalar field multiplies an arbitrary L¹ ∩ L² Hilbert-valued
space-time function. The moment estimate separates the three factors.
No spatial boundedness is used for the Hilbert kernel.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
open NonlinearEW.White
namespace Input

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}
  {w : ℝ → ℝ≥0∞} {u : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}
  (F : Input 2 H)

def energy := (∫ q, ‖F.val q‖) + ∫ q, ‖F.val q‖^2

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma energy_nn : 0 ≤ F.energy :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
lemma energy_le (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    (∫⁻ q, ‖F.val q‖ₑ^p) ≤ ENNReal.ofReal F.energy := by
  rw [energy,ENNReal.ofReal_add (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _),ofReal_integral_norm_eq_lintegral_eNorm F.int,
    ofReal_integral_eq_lintegral_ofReal F.sq (ae_of_all _ fun _ => sq_nonneg _),
    ← lintegral_add_left F.meas.eNorm]
  refine lintegral_mono fun q => ?_
  dsimp only
  rcases le_total ‖F.val q‖ₑ 1 with h|h
  · exact (ENNReal.rpow_le_self_of_le_one h hp).trans le_self_add
  apply (ENNReal.rpow_le_rpow_of_exponent_le h hp₂).trans
  rw [ENNReal.rpow_two,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact le_add_self

/-- The insertion-invariant integrand used for testing a mild equation. -/
def multiply (T : ℝ) (hw : Measurable w) (hu : Measurable (uncurry u))
    (hpred : ∀ r z n, r.1 ≤ z.1 → u r (n+Measure.dirac z) = u r n) :
    Jump (Space 2) H where
  val z n := if 0 < z.1 ∧ z.1 < T then
    ((w z.2.2).toReal * u (z.1,z.2.1) n) • F.val (z.1,z.2.1) else 0
  pred z y n hy := by rw [hpred _ _ _ hy]
  meas := by
    have h₁ := F.meas.comp
      (show Measurable (fun a : Profile.Z × Env => (a.1.1,a.1.2.1)) by fun_prop)
    have h₂ := hu.comp
      (show Measurable (fun a : Profile.Z × Env => ((a.1.1,a.1.2.1),a.2)) by fun_prop)
    exact Measurable.ite (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))
      (((hw.ennreal_toReal.comp
        (show Measurable (fun a : Profile.Z × Env => a.1.2.2) by fun_prop)).mul h₂).smul h₁)
      measurable_const

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma multiply_energy (hw : Measurable w) (hu : Measurable (uncurry u))
    (hpred : ∀ r z n, r.1 ≤ z.1 → u r (n+Measure.dirac z) = u r n)
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hB : B ≠ ∞)
    (hb : ∀ r, 0 ≤ r.1 → r.1 ≤ T → (∫⁻ ω, ‖u r (N ω)‖ₑ^p ∂P) ≤ B) (α : ℝ) :
    (∫⁻ ω, ∫⁻ z, ‖(F.multiply T hw hu hpred).val z (N ω)‖ₑ^p ∂intensity 2 α ∂P) ≤
      (∫⁻ z, w z^p ∂levyMeasure α) * (ENNReal.ofReal F.energy * B) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hj := ((F.multiply T hw hu hpred).sample_meas (N:=N)).eNorm.pow_const p
  have hK : Measurable (fun q => ‖F.val q‖ₑ^p * B) := (F.meas.eNorm.pow_const p).mul (measurable_const (a:=B))
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine le_trans ?_ ((lintegral_intensity (ν:=levyMeasure α) (lam:=volume)
    (fun z => w z^p) 0 (hw.pow_const p) hK T).trans_le ?_)
  · refine lintegral_mono fun z => ?_
    have hsec : Measurable (fun ω => ‖u (z.1,z.2.1) (N ω)‖ₑ ^ p) :=
      (hu.comp (measurable_const.prodMk N.measurable)).eNorm.pow_const p
    by_cases ht : 0 < z.1 ∧ z.1 < T
    · simp only [multiply,ite_eq_left ht,eNorm_smul,eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,mul_right_comm _ (‖u _ _‖ₑ ^ p) (‖F.val _‖ₑ ^ p),
        lintegral_const_mul _ hsec,← mul_assoc]
      exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow
        (by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
        hp₀.le) le_rfl) (hb (z.1,z.2.1) ht.1.le ht.2.le)
    · simp [multiply,ht,ENNReal.zero_rpow_of_pos hp₀]
  · refine mul_le_mul_right ?_ _
    apply (setLIntegral_le_lintegral _ _).trans
    rw [← lintegral_prod _ hK.aemeasurable,lintegral_mul_const' _ _ hB]
    exact mul_le_mul_left (F.energy_le hp hp₂) _

def residualJump (α β a T : ℝ) : Jump (Space 2) H :=
  F.multiply T (measurable_weight β a (cutHeight β))
    (Profile.flat.residual_meas α β a) (Profile.flat.residual_pred α β a)

omit [CompleteSpace H] in
lemma residual_int (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha₁ : a ≤ cutHeight β) (T : ℝ) :
    (∫⁻ ω, ∫⁻ z, ‖(F.residualJump α β a T).val z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ := by
  have h := F.multiply_energy (T:=T) (measurable_weight β a (cutHeight β))
    (Profile.flat.residual_meas α β a) (Profile.flat.residual_pred α β a) le_rfl
    (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
    (N:=N) (P:=P) (fun r hr _ => by
      simpa only [ENNReal.rpow_one] using Profile.flat.residual_mass hN hα hβ ha ha₁ r hr) α
  simp only [ENNReal.rpow_one,lintegral_weight hα hβ ha ha₁] at h
  exact (h.trans_lt (by finiteness)).ne

end Input
end NonlinearEW.Hilbert
