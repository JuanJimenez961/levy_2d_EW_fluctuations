import NonlinearEW.Flat
import NonlinearEW.LinearWasserstein

open MeasureTheory ProbabilityTheory StablePAM Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

def Probe.steinCost (D : Probe) :=
  Stein.linearCost D.data.o.asTest (D.data.o.C * (D.data.o.C * D.data.o.C))

/-- A finite-parameter estimate. Its first term is a coupling cost.
It need not be sharp for the distance between the laws. -/
theorem wasserstein_bound (D : Probe)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β p : ℝ}
    (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 3/2 ≤ α) (hp : α < p) (hp₂ : p < 2) (hβ : 0 < β)
    (hc : cost α β p D.t ≤ 1/4) (hv : 0 < D.data.o.asTest.variance) :
    wassersteinOne (P.map (D.fluctuation N α β)) (gaussianReal 0 D.data.o.asTest.variance) ≤
      ENNReal.ofReal (2 * D.data.oneCost α β p / fluctScale α β + D.steinCost * (2-α)) := by
  have ha' : 1 < α := by linarith
  have hb := hp.trans hp₂
  obtain ⟨X,hX,_⟩ := exists_integral D.data.o.asTest hN ha' hb
  rw [← D.normalization]
  exact Stein.compared D.data.o.asTest hN ha hb
    (fun q => by simpa only [Observation.asTest, Real.norm_eq_abs] using D.data.o.kernel_bdd q)
    hv hX D.data.normalized_meas (D.data.normalized_int hN ha' hb hβ.le)
    (D.data.affine_bound D.affine hN ha' hβ hp hp₂ hc hX)

/-- Convergence in first Wasserstein distance for a nonzero heat test. -/
theorem wasserstein_limit (D : Probe)
    {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 0))
    (hv : 0 < D.data.o.asTest.variance) :
    Tendsto (fun n => wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
      (gaussianReal 0 D.data.o.asTest.variance)) atTop (𝓝 0) := by
  have hc := cost_limit ha hb hβ h D.ht hg
  rw [mul_zero] at hc
  have he := (D.data.oneCost_limit ha hb hβ h hg).add ((h.const_sub 2).const_mul D.steinCost)
  rw [sub_self, mul_zero, add_zero] at he
  have hu := (ENNReal.continuous_ofReal.tendsto _).comp he
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    h.eventually (lt_mem_nhds (show (3:ℝ)/2 < 2 by norm_num))] with n hn an
  exact wasserstein_bound D (hN n) an.le (mid_left (hb n)) (mid_right (hb n)) (hβ n) hn.le hv

/-- Algebraic part of the two-frequency argument. The bounds on the
frequency errors are hypotheses, not a formalization of the expansion. -/
theorem two_frequencies {τ g C L D B w ε : ℝ} (hD : 0 < D)
    (h₁ : |τ*C-D*g| ≤ B*w + ε*(τ+g))
    (h₂ : |τ*(C+L)-D*g| ≤ B*w + ε*(τ+g)) :
    (D*L - (2*D+|C|+|C+L|)*ε)*(τ+g) ≤ (2*D+|C|+|C+L|)*B*w := by
  let x := τ*C-D*g
  let y := τ*(C+L)-D*g
  have ht : L*τ ≤ (B*w + ε*(τ+g)) + (B*w + ε*(τ+g)) := by
    rw [show L*τ = y-x by unfold x y; ring]
    exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add h₂ h₁))
  have hg : D*L*g ≤ |C| *(B*w + ε*(τ+g)) + |C+L| *(B*w + ε*(τ+g)) := by
    rw [show D*L*g = C*y-(C+L)*x by unfold x y; ring]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left ht hD.le, hg]
end NonlinearEW.Flat
