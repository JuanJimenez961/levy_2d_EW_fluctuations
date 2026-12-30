import NonlinearEW.JumpFacts
import NonlinearEW.OrderedBilinear

/-!
# Product formula for two predictable compensated integrals

Both integrands are in the first and second moment domains. We split
the two pathwise integrals by time. The difference between the two
conventions at the current jump supplies the diagonal term.
-/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

section Deterministic
variable {A : Type} [MeasurableSpace A] {t : A → ℝ} {f g : A → ℝ}
    {ν μ : Measure A} [SFinite ν] [SFinite μ]

theorem staggered (ht : Measurable t) (hf : Integrable f ν) (hg : Integrable g μ) :
    Integrable (fun x => f x * timePrelimit t μ g (t x)) ν ∧
    Integrable (fun y => g y * timePrimitive t ν f (t y)) μ ∧
    (∫ x, f x ∂ν) * (∫ y, g y ∂μ) =
      (∫ x, f x * timePrelimit t μ g (t x) ∂ν) +
      (∫ y, g y * timePrimitive t ν f (t y) ∂μ) := by
  let s := {z : A × A | t z.2 < t z.1}
  let H (z : A × A) := f z.1 * g z.2
  have hs : MeasurableSet s := measurableSet_lt (ht.comp measurable_snd) (ht.comp measurable_fst)
  have h : Integrable H (ν.prod μ) := hf.mul_prod hg
  have hl := h.indicator hs
  have hr := h.indicator hs.compl
  have he (x : A) : (∫ y, s.indicator H (x,y) ∂μ) = f x * timePrelimit t μ g (t x) := by
    rw [timePrelimit,← integral_indicator (ht measurableSet_Iio),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h' : t y < t x <;> simp [s,Set.indicator,H,h']
  have he' (y : A) : (∫ x, sᶜ.indicator H (x,y) ∂ν) = g y * timePrimitive t ν f (t y) := by
    rw [timePrimitive,← integral_indicator (ht measurableSet_Iic),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h' : t x ≤ t y <;> simp [s,Set.indicator,H,not_lt,h',mul_comm]
  refine ⟨by simp_rw [← he]; exact hl.integral_prod_left,
    by simp_rw [← he']; exact hr.integral_prod_right,?_⟩
  simp_rw [← he,← he']
  rw [← integral_prod _ hl,← integral_prod_symm _ hr,← integral_add hl hr,
    ← integral_prod_mul f g]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ s <;> simp [hz,Set.indicator,H]

theorem staggered_sub (ht : Measurable t) (hf : Integrable f ν) (hg : Integrable g ν)
    (hf' : Integrable f μ) (hg' : Integrable g μ) :
    ((∫ x, f x ∂ν) - ∫ x, f x ∂μ) * ((∫ y, g y ∂ν) - ∫ y, g y ∂μ) =
      ((∫ x, f x * (timePrelimit t ν g (t x) - timePrelimit t μ g (t x)) ∂ν) -
        ∫ x, f x * (timePrelimit t ν g (t x) - timePrelimit t μ g (t x)) ∂μ) +
      ((∫ x, g x * (timePrimitive t ν f (t x) - timePrimitive t μ f (t x)) ∂ν) -
        ∫ x, g x * (timePrimitive t ν f (t x) - timePrimitive t μ f (t x)) ∂μ) := by
  obtain ⟨ha,hb,h₁⟩ := staggered ht hf hg
  obtain ⟨hc,hd,h₂⟩ := staggered ht hf hg'
  obtain ⟨he,hf,h₃⟩ := staggered ht hf' hg
  obtain ⟨hg,hh,h₄⟩ := staggered ht hf' hg'
  simp only [mul_sub]
  rw [sub_mul,sub_mul,h₁,h₂,h₃,h₄,integral_sub ha hc,integral_sub he hg,
    integral_sub hb hf,integral_sub hd hh]
  ring

end Deterministic

def cross (α : ℝ) (F G : Input d) : Input d :=
  fun z m => F z m * before α G z.1 m

def diagonal (F G : Input d) : Input d := fun z m => F z m * G z m

attribute [local irreducible] before current

theorem cross_meas (α : ℝ) (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G)) :
    Measurable (uncurry (cross α F G)) :=
  hf.mul ((before_meas α hg).comp (show Measurable fun a : Jump d × Env d => (a.1.1,a.2)
    from measurable_fst.fst.prodMk measurable_snd))

theorem cross_pred (α : ℝ) (hf : IsPredictableFun F) (hg : IsPredictableFun G) :
    IsPredictableFun (cross α F G) := by
  intro z w m h
  rw [cross,cross,hf _ _ _ h,before_dirac _ hg _ _ _ h]

theorem paths (hN : SatisfiesMecke N P (intensity d α))
    (hf : PredictableDomain N P (intensity d α) F) :
    ∀ᵐ ω ∂P, Integrable (fun z => F z (N ω)) (N ω) ∧
      Integrable (fun z => F z (N ω)) (intensity d α) :=
  ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hf.meas (by simp) hf.pred hf.first

theorem time_intensity (hN : SatisfiesMecke N P (intensity d α))
    (hf : PredictableDomain N P (intensity d α) F) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂intensity d α, current α F z.1 (N ω) = before α F z.1 (N ω) := by
  have hu : Measurable (fun u : Ω × Jump d => (u.2.1,N u.1)) :=
    measurable_snd.fst.prodMk (N.measurable.comp measurable_fst)
  rw [Measure.ae_ae_comm (p := fun (ω : Ω) (z : Jump d) =>
    current α F z.1 (N ω) = before α F z.1 (N ω)) (measurableSet_eq_fun
      ((current_meas α hf.meas).comp hu) ((before_meas α hf.meas).comp hu))]
  refine ae_of_all _ fun z => ?_
  filter_upwards [paths hN hf,ae_finitize_eq hN,ae_noise_time_slice_zero hN z.1] with ω hi hf hz
  rw [← sub_eq_zero,increment _ _ _ hf hi.1 hi.2,Measure.restrict_eq_zero.mpr hz,
    integral_zero_measure]

theorem product_formula (hN : SatisfiesMecke N P (intensity d α))
    (hf : PredictableDomain N P (intensity d α) F)
    (hg : PredictableDomain N P (intensity d α) G)
    (h₁ : PredictableDomain N P (intensity d α) (cross α G F))
    (h₂ : PredictableDomain N P (intensity d α) (diagonal F G)) :
    ∀ᵐ ω ∂P, compInt F (intensity d α) (N ω) * compInt G (intensity d α) (N ω) =
      compInt (cross α F G) (intensity d α) (N ω) +
      compInt (cross α G F) (intensity d α) (N ω) +
      compInt (diagonal F G) (intensity d α) (N ω) +
      ∫ z, F z (N ω) * G z (N ω) ∂intensity d α := by
  filter_upwards [paths hN hf,paths hN hg,paths hN h₁,paths hN h₂,
    ae_finitize_eq hN,ae_noise_restrict_own_time hN,time_intensity hN hf]
    with ω hi hj h₁ h₂ hfin hnoise htime
  have he :
      compInt F (intensity d α) (N ω) * compInt G (intensity d α) (N ω) =
        compInt (cross α F G) (intensity d α) (N ω) +
        compInt (fun z m => G z m * current α F z.1 m) (intensity d α) (N ω) := by
    simp only [compInt,cross,before,current,hfin]
    exact staggered_sub measurable_fst hi.1 hj.1 hi.2 hj.2
  have hn : (∫ z, G z (N ω) * current α F z.1 (N ω) ∂N ω) =
      (∫ z, cross α G F z (N ω) ∂N ω) + (∫ z, diagonal F G z (N ω) ∂N ω) := by
    rw [← integral_add h₁.1 h₂.1]
    refine integral_congr_ae ?_
    filter_upwards [hnoise] with z hz
    have he := increment _ _ _ hfin hi.1 hi.2 z.1
    rw [hz,integral_dirac] at he
    rw [cross,diagonal,sub_eq_iff_eq_add.mp he]
    ring
  have hm : (∫ z, G z (N ω) * current α F z.1 (N ω) ∂intensity d α) =
      (∫ z, cross α G F z (N ω) ∂intensity d α) :=
    integral_congr_ae (htime.mono fun _ h => congrArg (_ * ·) h)
  rw [he]
  unfold compInt
  rw [hn,hm]
  unfold diagonal
  ring

end NonlinearEW.Positive.Moment
