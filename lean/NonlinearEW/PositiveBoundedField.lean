import NonlinearEW.PositivePastEnergy

/-! # Predictable fields of bounded size and support of finite intensity -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

attribute [local irreducible] before current

variable {S : Set (Jump d)} {B C : ℝ}

structure BoundedField (α : ℝ) (S : Set (Jump d)) (B : ℝ) (F : Input d) : Prop where
  meas : Measurable (uncurry F)
  pred : IsPredictableFun F
  set : MeasurableSet S
  finite : intensity d α S ≠ ∞
  supp : ∀ z ∉ S, ∀ m, F z m = 0
  bound : ∀ z m, |F z m| ≤ B

def size (α : ℝ) (F : Input d) (m : Env d) : ℝ≥0∞ :=
  ∫⁻ z, ‖F z m‖ₑ ^ 2 ∂intensity d α

def budget (α : ℝ) (S : Set (Jump d)) (B : ℝ) :=
  ENNReal.ofReal B ^ 2 * intensity d α S

theorem size_meas (α : ℝ) (h : Measurable (uncurry F)) : Measurable (size α F) :=
  (h.eNorm.pow_const (2:ℕ)).lintegral_prod_left

theorem budget_finite (h : intensity d α S ≠ ∞) (B : ℝ) : budget α S B ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h

theorem unit_bound (x : ℝ≥0∞) : x ≤ 1+x^2 := by
  rcases le_total x 1 with h|h
  · exact h.trans (le_add_of_nonneg_right bot_le)
  exact (le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)).trans (le_add_of_nonneg_left bot_le)

omit [IsSFiniteKernel N] in
theorem domain_of_support (hf : Measurable (uncurry F)) (hp : IsPredictableFun F)
    (hS : MeasurableSet S) (hν : intensity d α S ≠ ∞)
    (hs : ∀ z ∉ S, ∀ m, F z m = 0)
    (h₂ : (∫⁻ ω, size α F (N ω) ∂P) ≠ ∞) :
    PredictableDomain N P (intensity d α) F := by
  refine ⟨hf,hp,?_,h₂⟩
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hν,h₂⟩) ?_
  rw [← show (∫⁻ _ω, intensity d α S ∂P) = intensity d α S by simp,
    ← lintegral_add_left measurable_const]
  refine lintegral_mono fun ω => ?_
  unfold size
  rw [← lintegral_indicator_one (μ := intensity d α) hS,
    ← lintegral_add_left (show Measurable (S.indicator (1 : Jump d → ℝ≥0∞)) from
      measurable_const.indicator hS)]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ S
  · simp only [indicator_of_mem hz,Pi.one_apply]
    exact unit_bound _
  rw [hs _ hz,eNorm_zero]
  exact bot_le

namespace BoundedField

theorem size_bound (hf : BoundedField α S B F) (m : Env d) :
    size α F m ≤ budget α S B := by
  unfold size budget
  rw [← lintegral_indicator_const hf.set]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz,Real.eNorm_eq_ofReal_abs]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hf.bound z m)) _
  rw [hf.supp _ hz,eNorm_zero]
  simp

theorem budget_ne_top (hf : BoundedField α S B F) : budget α S B ≠ ∞ :=
  budget_finite hf.finite _

omit [IsSFiniteKernel N] in
theorem domain (hf : BoundedField α S B F) : PredictableDomain N P (intensity d α) F := by
  refine domain_of_support hf.meas hf.pred hf.set hf.finite hf.supp ?_
  refine ne_top_of_le_ne_top hf.budget_ne_top ?_
  exact (lintegral_mono (fun ω => hf.size_bound (N ω))).trans_eq (by simp)

theorem diag (hf : BoundedField α S B F) (hg : BoundedField α S C G) :
    BoundedField α S (B*C) (diagonal F G) := by
  refine ⟨hf.meas.mul hg.meas,?_,hf.set,hf.finite,?_,?_⟩
  · intro z w m h
    rw [diagonal,diagonal,hf.pred _ _ _ h,hg.pred _ _ _ h]
  · intro z hz m
    rw [diagonal,hf.supp _ hz,zero_mul]
  · intro z m
    rw [diagonal,abs_mul]
    exact mul_le_mul (hf.bound _ _) (hg.bound _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hf.bound z m))

theorem cross_bound (hN : SatisfiesMecke N P (intensity d α))
    (hf : BoundedField α S B F) (hg : BoundedField α S C G) :
    (∫⁻ ω, size α (cross α F G) (N ω) ∂P) ≤
      ∫⁻ ω, ‖compInt G (intensity d α) (N ω)‖ₑ ^ 2 * size α F (N ω) ∂P := by
  have hR : Measurable fun p : Ω × Jump d =>
      ‖compInt G (intensity d α) (N p.1)‖ₑ ^ 2 * ‖F p.2 (N p.1)‖ₑ ^ 2 :=
    (((measurable_compInt_kernel N hg.meas).comp measurable_fst).eNorm.pow_const (2:ℕ)).mul
      (((measurable_comp_kernel hf.meas).comp measurable_swap).eNorm.pow_const (2:ℕ))
  have hL : Measurable fun p : Ω × Jump d => ‖cross α F G p.2 (N p.1)‖ₑ ^ 2 :=
    ((measurable_comp_kernel (cross_meas α hf.meas hg.meas)).comp measurable_swap).eNorm.pow_const _
  have hm (m : Env d) : Measurable fun z => ‖F z m‖ₑ ^ 2 :=
    ((hf.meas.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const _)
  unfold size
  simp_rw [← lintegral_const_mul _ (hm _)]
  conv_lhs => rw [lintegral_lintegral_swap hL.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hR.aemeasurable]
  refine lintegral_mono fun z => ?_
  have h : Measurable (F z) := hf.meas.comp (measurable_const.prodMk measurable_id)
  have hp : Past z.1 (F z) := fun w m hw => hf.pred z w m hw
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
    (past_contraction hN hg.domain h (hf.bound z) hp)
  rw [cross,eNorm_mul,mul_pow,mul_comm]

theorem cross_domain (hN : SatisfiesMecke N P (intensity d α))
    (hf : BoundedField α S B F) (hg : BoundedField α S C G) :
    PredictableDomain N P (intensity d α) (cross α F G) := by
  refine domain_of_support (cross_meas _ hf.meas hg.meas) (cross_pred _ hf.pred hg.pred)
    hf.set hf.finite (by intro z hz m; rw [cross,hf.supp _ hz,zero_mul]) ?_
  have hi := ((hg.domain (N := N) (P := P)).one_step hN).1.second
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hi hf.budget_ne_top)
    ((cross_bound hN hf hg).trans ?_)
  rw [← lintegral_mul_const' _ _ hf.budget_ne_top]
  exact lintegral_mono fun ω => mul_le_mul' le_rfl (hf.size_bound _)

end BoundedField
end NonlinearEW.Positive.Moment
