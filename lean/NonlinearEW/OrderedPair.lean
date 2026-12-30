import NonlinearEW.OrderedProduct
import NonlinearEW.OrderedSecond

/-!
# Pairing a full square-integrable chaos against one ordered integral

Only the matching homogeneous order contributes. Order zero is
included, so the statement applies also to an empty product.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}
open NonlinearEW.Positive.Moment (spanCut spanCut_domain spanCut_tendsto)
open scoped RealInnerProductSpace
variable {J : ℕ → Path X → ℝ}

theorem Square.zero_ae (hf : Square (simplex μ 0 t) F) (hN : SatisfiesMecke N P μ) :
    ⇑(hf.variableL2 hN) =ᵐ[P] fun _ => F 0 := by
  have hi : Integrable F (simplex μ 0 t) := by
    rw [simplex_zero]
    exact integrable_dirac' hf.meas.stronglyMeasurable (by simp)
  exact integralL2_ae hN ⟨hf.meas,hi,hf.lp⟩

theorem Square.pairing (hf : Square (simplex μ k t) F) (hg : Square (simplex μ k t) G)
    (hN : SatisfiesMecke N P μ) :
    (∫ ω, hf.variableL2 hN ω * hg.variableL2 hN ω ∂P) = ∫ p, F p * G p ∂simplex μ k t := by
  rw [variableL2,variableL2,← inner_eq_integral,LinearIsometry.inner_map_map,inner_toLp]

theorem SecondSeries.matching (h : SecondSeries μ t J) (hN : SatisfiesMecke N P μ)
    (F : Lp ℝ 2 (simplex μ (k+1) t)) :
    ⟪integralL2 hN (k+1) t F,series hN h.orders⟫ = ⟪F,h.orders k⟫ := by
  have hi := (hasSum_series hN h.summable).mapL (innerSL ℝ (integralL2 hN (k+1) t F))
  change HasSum (fun i => ⟪integralL2 hN (k+1) t F, integralL2 hN (i+1) t (h.orders i)⟫)
    ⟪integralL2 hN (k+1) t F,series hN h.orders⟫ at hi
  rw [← hi.tsum_eq,tsum_eq_single k,LinearIsometry.inner_map_map]
  exact fun i hi => integralL2_orthogonal hN (Nat.succ_injective.ne hi.symm) F _

theorem SecondSeries.pairing (h : SecondSeries μ t J) (hN : SatisfiesMecke N P μ)
    (hf : Square (simplex μ k t) F) :
    (∫ ω, hf.variableL2 hN ω * h.value hN ω ∂P) = ∫ p, F p * J k p ∂simplex μ k t := by
  cases k with
  | zero =>
    have he : (fun ω => hf.variableL2 hN ω * h.value hN ω) =ᵐ[P]
        fun ω => F 0 * h.value hN ω := (hf.zero_ae hN).mul EventuallyEq.rfl
    rw [integral_congr_ae he,integral_const_mul,h.mean,simplex_zero,
      integral_dirac' (fun p => F p * J 0 p) _ (hf.meas.mul (h.meas _)).stronglyMeasurable]
  | succ k =>
    simp only [value,mul_add]
    have hi := Lp.memLp (hf.variableL2 hN)
    have hj := Lp.memLp (series hN h.orders)
    rw [integral_add ((hi.integrable (by norm_num)).mul_const (J 0 0))
      (show Integrable (fun ω => hf.variableL2 hN ω * series hN h.orders ω) P from
        hi.integrable_mul hj),integral_mul_const,hf.mean,zero_mul,zero_add,
      ← inner_eq_integral,Square.variableL2,h.matching hN,orders,inner_toLp]

omit [SigmaFinite μ] in
theorem SecondSeries.square (h : SecondSeries μ t J) (k : ℕ) :
    Square (simplex μ k t) (J k) := by
  cases k with
  | zero =>
    refine ⟨h.meas _,?_⟩
    rw [simplex_zero]
    exact (memLp_const _).ae_eq <| EventuallyEq.symm (ae_eq_dirac' (h.meas 0))
  | succ n => exact ⟨h.meas _,h.kernel_memLp n⟩

end NonlinearEW.Ordered
