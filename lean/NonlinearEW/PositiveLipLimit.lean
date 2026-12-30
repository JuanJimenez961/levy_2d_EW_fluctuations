import NonlinearEW.PositiveSchedule

/-!
# Passing from Lipschitz bounds to a Gaussian law
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real
open NonlinearEW.Positive.Normal
open NonlinearEW.White (Profile)
variable {ι : Type*} [Fintype ι] {α β κ : ℕ → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)] {g : ℝ}


theorem target_gaussian {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ≥0) :
    target (Real.sqrt (a:ℝ)) f = ∫ z, f z ∂gaussianReal 0 a := by
  have he := gaussianReal_map_const_mul (μ:=0) (v:=1) (Real.sqrt (a:ℝ))
  rw [mul_zero,mul_one] at he
  have hv : NNReal.mk (Real.sqrt (a:ℝ) ^ 2) (sq_nonneg _) = a :=
    NNReal.eq (Real.sq_sqrt a.coe_nonneg)
  rw [hv] at he
  rw [← he, integral_map (by fun_prop) hf.aestronglyMeasurable]
  rfl

theorem unit_rescale {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith 1 (fun t => f t / ((L:ℝ)+1)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hp : 0 < (L:ℝ)+1 := by positivity
  rw [NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,
    ← Real.dist_eq]
  exact (hf.dist_le_mul x y).trans (by nlinarith [dist_nonneg (x:=x) (y:=y)])

theorem law_of_unit_lip {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, Measurable (X n))
    (a : ℝ≥0) (h : ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (target (Real.sqrt (a:ℝ)) f))) :
    TendstoInDistribution X atTop id P (gaussianReal 0 a) := by
  refine ⟨fun n => (hX n).aemeasurable,aemeasurable_id,
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f _ ⟨L,hL⟩
  change Tendsto (fun i => ∫ z, f z ∂(P i).map (X i)) atTop
    (𝓝 (∫ z, f z ∂(gaussianReal 0 a).map id))
  rw [Measure.map_id]
  have hh := h _ (unit_rescale hL)
  rw [target_gaussian (unit_rescale hL).continuous.measurable] at hh
  simp_rw [integral_div] at hh
  have he := hh.mul_const ((L:ℝ)+1)
  have hn : (L:ℝ)+1 ≠ 0 := by positivity
  simp only [div_mul_cancel₀ _ hn] at he
  exact he.congr fun n => (integral_map (hX n).aemeasurable
    hL.continuous.measurable.aestronglyMeasurable).symm

theorem law_of_lip_bound {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, Measurable (X n))
    (a : ℝ≥0) {u e : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 (a:ℝ))) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      ∀ᶠ n in atTop, |(∫ ω, f (X n ω) ∂P n) - target (Real.sqrt (u n)) f| ≤ e n) :
    TendstoInDistribution X atTop id P (gaussianReal 0 a) := by
  refine law_of_unit_lip hX a fun f hf => ?_
  have hs := ((hu.sqrt.sub_const (Real.sqrt (a:ℝ))).abs.mul_const (Stein.m 1))
  rw [sub_self,abs_zero,zero_mul] at hs
  have hc := he.add hs
  rw [add_zero] at hc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [h f hf] with n hn
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans (add_le_add hn (target_lip hf _ _))

end NonlinearEW.Positive
