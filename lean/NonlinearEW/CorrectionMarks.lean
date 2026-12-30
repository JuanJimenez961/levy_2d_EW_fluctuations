import NonlinearEW.CorrectionTaylor

/-! One untested mark on either side of the heat kernel. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def linkBound (M : ℝ) := D.bound * M * D.t

lemma linkBound_nn (h : 0 ≤ M) : 0 ≤ linkBound D M := by
  unfold linkBound
  positivity [bound_nn D, D.ht]

lemma contract_mark {z : Z} {k : Z → ℝ} (hs : Side D α β a b z k) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a) (hM : 1 ≤ M)
    (hb : b ≤ M * Stein.cutoff α) (hm : Measurable k) :
    Integrable (fun y => |k y| * mark α a b y.2.2) (intensity 2 α) ∧
    (∫ y, |k y| * mark α a b y.2.2 ∂intensity 2 α) ≤
      linkBound D M * fluctScale α β * mark α a b z.2.2 := by
  obtain ⟨τ,r,hτ,he,hr,hk⟩ := hs
  let w := fun u => weight β a b u * weight (noiseScale α) a b u
  have hw : Measurable w := (measurable_weight _ _ _).mul (measurable_weight _ _ _)
  let c := ENNReal.ofReal (D.bound * mark α a b z.2.2)
  have hpoint (y : Z) : ‖|k y| * mark α a b y.2.2‖ₑ ≤ c * link heat w 0 r (τ y) := by
    rw [eNorm_mul,Real.eNorm_eq_ofReal_abs,abs_abs,← Real.eNorm_eq_ofReal_abs,
      mark_enorm hα h₂ ha]
    refine (mul_le_mul' (hk y) le_rfl).trans_eq ?_
    simp only [link,w,he,c]
    split_ifs <;> ring
  have hd := bound_nn D
  have ht := fluctScale_pos hα h₂ hβ
  have hz := mark_nn hα h₂ ha b z.2.2
  have h₀ := zero_le_one.trans hM
  have hbound : (∫⁻ y, ‖|k y| * mark α a b y.2.2‖ₑ ∂intensity 2 α) ≤
      ENNReal.ofReal (linkBound D M * fluctScale α β * mark α a b z.2.2) := by
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hτ.lintegral_comp (link_meas hw r),link_mass hw]
    refine (mul_le_mul' le_rfl (mul_le_mul' (mark_budget hα h₂ hβ ha hM hb)
      (ENNReal.ofReal_le_ofReal hr.2))).trans_eq ?_
    unfold linkBound
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hi : Integrable (fun y => |k y| * mark α a b y.2.2) (intensity 2 α) :=
    ⟨(hm.norm.mul ((mark_meas α a b).comp measurable_snd.snd)).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  have hh := ofReal_integral_norm_eq_lintegral_eNorm hi
  have hn : ∀ y : Z, ‖|k y| * mark α a b y.2.2‖ = |k y| * mark α a b y.2.2 :=
    fun y => Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mark_nn hα h₂ ha b _))
  simp only [hn] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [linkBound_nn D h₀])).mp (hh.trans_le hbound)

lemma smaller {L₁ L₂ : Z → ℝ} {z : Z} (h : Side D α β a b z L₁)
    (hk : ∀ y, |L₂ y| ≤ |L₁ y|) : Side D α β a b z L₂ := by
  rcases h with ⟨u,s,h₁,h₂,h₃,h₄⟩
  refine ⟨u,s,h₁,h₂,h₃,fun y => le_trans ?_ (h₄ y)⟩
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hk y)

variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a)
include hα h₂ hβ ha in
lemma sides (b δ : ℝ) (z : Z) :
    Side D α β a b z (kept D α β a b δ z) ∧
    Side D α β a b z (fun y => kept D α β a b δ y z) :=
  ⟨smaller D (row_side D hα h₂ ha.le β b z) (kept_le D α β a b δ z),
    smaller D (col_side D hα h₂ hβ ha.le b z) (fun y => kept_le D α β a b δ y z)⟩

end NonlinearEW.Sharp.Correction
