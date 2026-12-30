import NonlinearEW.CoupledFirstLimit

/-!
# The one-vertex grid sum converges in L¹ to the stable input

The endpoint is a signed test. The number of cells may be a different
positive integer in each row, with no growth restriction. The Poisson
spaces themselves may also depend on the row.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
    {X : (n : ℕ) → Ω n → ℝ} {α β κ : ℕ → ℝ} {G T k H U : ℝ} {B : Test 2}
    (s : Schedule G T 0 1) (g : Control T B.val H U) (hB : supported T B)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hs : ∀ n, Setup (α n) (β n) (κ n) (minimumCap T G / β n) (s.mesh.margin (2-α n)))
    (hX : ∀ n, IsIntegral B (α n) (N n) (P n) (X n))
    (h : Tendsto α atTop (𝓝 2)) (hk : Tendsto κ atTop (𝓝 k)) (hk₀ : 0 < k)

include hB hX h hk hk₀

theorem l1_limit (J : ℕ → ℕ) [∀ n, NeZero (J n)] :
    Tendsto (fun n => ∫ ω, |restricted (hN n) (hs n) g s.horizon.le 1 (J n) ω -
      X n ω| ∂P n) atTop (𝓝 0) := by
  have ha := h.eventually_const_lt (by norm_num : (1:ℝ) < 2)
  have hl := loss_limit_eventually B s ha (Eventually.of_forall fun n => (hs n).upper)
    (Eventually.of_forall fun n => (hs n).beta)
    (Eventually.of_forall fun n => (hs n).coupling) h hk hk₀
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => abs_nonneg _) ?_ hl
  filter_upwards [ha] with n hn
  exact l1_bound (hN n) (hs n) hn g s.horizon.le hB (hX n) (J n)

theorem eLpNorm_limit (J : ℕ → ℕ) [∀ n, NeZero (J n)] :
    Tendsto (fun n => eLpNorm (restricted (hN n) (hs n) g s.horizon.le 1 (J n) -
      X n) 1 (P n)) atTop (𝓝 0) := by
  have hl := ENNReal.tendsto_ofReal (l1_limit s g hB hN hs hX h hk hk₀ J)
  rw [ENNReal.ofReal_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hi := (restricted_centered (hN n) (hs n) g s.horizon.le 1 (J n)).int.sub (hX n).int
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact ofReal_integral_norm_eq_lintegral_eNorm hi

end NonlinearEW.CoupledFirst
