import NonlinearEW.HilbertResidual

/-!
# The entire affine mild equation at a positive lower cutoff

The upper tail and the small final jumps both use the full pre-jump
field. Splitting only the last link preserves this property.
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

def pre (α β a : ℝ) :=
  profileVersion α (weightTop β a) 0 Profile.flat.val (massTop α β a)

lemma pre_meas (α β a : ℝ) : Measurable (uncurry (pre α β a)) :=
  measurable_profileVersion _ (measurable_weightTop _ _) _ _ Profile.flat.heatFlow.measurable

lemma pre_pred (α β a : ℝ) (r : SpaceTime 2) (z : Profile.Z) (n : Env) (hr : r.1 ≤ z.1) :
    pre α β a r (n+Measure.dirac z) = pre α β a r n :=
  profileVersion_add_dirac _ _ _ _ _ _ _ _ hr

omit [IsSFiniteKernel N] in
lemma pre_ae (hN : SatisfiesMecke N P (intensity 2 α)) (β a : ℝ) :
    ∀ᵐ ω ∂P, ∀ r, pre α β a r (N ω) = (cutoffSolTop α β a (N ω) r).toReal := by
  filter_upwards [ae_finitize_eq hN] with ω hω
  intro r
  simp only [pre,profileVersion,hω]
  rfl

lemma pre_mean (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (r : SpaceTime 2) (hr : 0 ≤ r.1) :
    (∫⁻ ω, ‖pre α β a r (N ω)‖ₑ ∂P) ≤ 1 := by
  refine (lintegral_mono_ae ?_).trans (top_mean Profile.flat hN hα hβ ha r hr).le
  filter_upwards [pre_ae hN β a] with ω hω
  rw [hω,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

def lastJump (α β a T : ℝ) (hw : Measurable w) : Jump (Space 2) H :=
  F.multiply T hw (pre_meas α β a) (pre_pred α β a)

def last (N : Kernel Ω Profile.Z) (α β a T : ℝ) (hw : Measurable w) (ω : Ω) : H :=
  (F.lastJump α β a T hw).compensated (intensity 2 α) (N ω)

omit [CompleteSpace H] in
lemma last_meas (α β a T : ℝ) (hw : Measurable w) :
    Measurable (F.last N α β a T hw) := (F.lastJump α β a T hw).measurable

omit [CompleteSpace H] in
lemma last_energy (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (T : ℝ) (hw : Measurable w) :
    (∫⁻ ω, ∫⁻ z, ‖(F.lastJump α β a T hw).val z (N ω)‖ₑ ∂intensity 2 α ∂P) ≤
      (∫⁻ z, w z ∂levyMeasure α) * ENNReal.ofReal F.energy := by
  have h := F.multiply_energy (N:=N) (P:=P) (T:=T) (B:=1) hw (pre_meas α β a)
    (pre_pred α β a) le_rfl (by norm_num) (by norm_num)
    (fun r hr _ => by simpa only [ENNReal.rpow_one] using pre_mean hN hα hβ ha r hr) α
  simp only [ENNReal.rpow_one,mul_one] at h
  exact h

omit [CompleteSpace H] in
lemma last_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (T : ℝ) (hw : Measurable w) :
    (∫⁻ ω, ‖F.last N α β a T hw ω‖ₑ ∂P) ≤
      2 * ((∫⁻ z, w z ∂levyMeasure α) * ENNReal.ofReal F.energy) :=
  ((F.lastJump α β a T hw).first_moment (meckeOn_of_satisfiesMecke hN _)).trans
    (mul_le_mul_right (F.last_energy hN hα hβ ha T hw) _)

omit [CompleteSpace H] in
lemma last_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (T : ℝ) (hw : Measurable w)
    (hm : (∫⁻ z, w z ∂levyMeasure α) ≠ ∞) :
    (∫⁻ ω, ∫⁻ z, ‖(F.lastJump α β a T hw).val z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hm ENNReal.ofReal_ne_top)
    (F.last_energy hN hα hβ ha T hw)

lemma weight_split {b : ℝ} (h : a ≤ b) (β z : ℝ) :
    (weightTop β a z).toReal = (weight β a b z).toReal + (weightTop β b z).toReal := by
  simp only [weightTop,weight,indicator,mem_Ioi,mem_Ioc]
  split_ifs <;> simp <;> grind

omit [CompleteSpace H] in
lemma last_split (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (T : ℝ) {b : ℝ} (hab : a ≤ b) :
    F.last N α β a T (measurable_weightTop β a) =ᵐ[P]
      F.last N α β a T (measurable_weight β a b) + F.last N α β a T (measurable_weightTop β b) := by
  have hM := meckeOn_of_satisfiesMecke hN univ
  have h₁ := F.last_int hN hα hβ ha T (measurable_weight β a b)
    ((lintegral_weight hα hβ ha hab).trans_ne ENNReal.ofReal_ne_top)
  have h₂ := F.last_int hN hα hβ ha T (measurable_weightTop β b)
    ((lintegral_weightTop hα hβ (ha.trans_le hab)).trans_ne ENNReal.ofReal_ne_top)
  let J := fun (w : ℝ → ℝ≥0∞) (hw : Measurable w) => F.lastJump α β a T hw
  have he (z n) : (J _ (measurable_weightTop β a)).val z n =
      (J _ (measurable_weight β a b)).val z n + (J _ (measurable_weightTop β b)).val z n := by
    simp only [J,lastJump,multiply,weight_split hab β,add_mul,add_smul]
    split <;> simp
  filter_upwards [(J _ (measurable_weight β a b)).ae_integrable hM h₁,
    (J _ (measurable_weightTop β b)).ae_integrable hM h₂] with ω hω hω'
  simp only [Pi.add_apply,last,Jump.compensated,centered]
  unfold J at he hω hω'
  simp_rw [he]
  rw [integral_add hω.1 hω'.1,integral_add hω.2 hω'.2]
  abel

end Input
end NonlinearEW.Hilbert
