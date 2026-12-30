import NonlinearEW.OrderedRecovery

/-!
# Subcritical pointwise lognormal law for the original stable PAM

The index, coupling, and Mecke realization may all vary with the
sequence. The only limiting assumptions are convergence of the
stability index to two and convergence of the rescaled strength
to an interior subcritical value.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (A C U radius critical subcritical strictMass totalMass zParam
  fromLog fixedUpper Region minimumCap)
open Real
variable {z g G ρ τ t b K M : ℝ} {m n i j J : ℕ}
  {α β κ : ℕ → ℝ}
open NonlinearEW.Positive (Plane)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom Plane)} [∀ n, IsSFiniteKernel (N n)]
  (h : Approach α β κ g) (D : Design t M K b)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
open NonlinearEW.White (Profile strength strength_pos)
open IndependentArray (logLaw)
variable {ε B : ℝ} {f : ℝ → ℝ}

namespace Approach
include h hN

theorem point_tests (hg : g ∈ Ioo 0 critical) (ht : 0 < t) (x : Plane)
    (hf : UnitTest f B) :
    Tendsto (fun n => ∫ ω, f (Profile.flat.full (N n) (α n) (β n) (t,x) ω) ∂P n)
      atTop (𝓝 (testLog f (A (g/(4*π))))) := by
  obtain ⟨G,ρ,M,s⟩ := safe_exists hg ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/5 := by positivity
  obtain ⟨m,K,hK,b,hb,hc,ht'⟩ := choose_capture hf hg he
  let D : Design t M K b := ⟨ht,s.size,hK,hb⟩
  have ha := h.array D hN x m
  filter_upwards [h.recovery D hN hg s x m he hc,
    Metric.tendsto_nhds.mp (ha.tests hf) _ he,h.eventually_safe s,ha.product_second]
    with n hl hr hs hp'
  have hd := hs.2
  have hp := hp'.1
  have hx := Profile.flat.full_int (q:=(t,x)) (hN n) hd.alpha (h.beta n).le ht.le
  have hi := (Positive.Normal.lip_diff hx (hp.integrable (by norm_num)) hf.lip).trans hl
  rw [Real.dist_eq] at hr ⊢
  refine (abs_sub_le _ (∫ ω, f (productOf (tests D h hN x m n) (depth α n) ω) ∂P n)
    _).trans_lt ?_
  have hy := (abs_sub_le _ (testLog f (captured g K b m)) (testLog f (A (g/(4*π))))).trans_lt
    (add_lt_add hr ht')
  exact (add_lt_add_of_le_of_lt hi hy).trans (by linarith)

theorem point_law (hg : g ∈ Ioo 0 critical) (ht : 0 < t) (x : Plane) :
    TendstoInDistribution (fun n => Profile.flat.full (N n) (α n) (β n) (t,x))
      atTop (logLaw (A (g/(4*π)))) P (gaussianReal 0 1) :=
  distribution_of_tests (fun _ => (Profile.flat.full_at _).aemeasurable)
    (by unfold logLaw; fun_prop) (fun _ _ => h.point_tests hN hg ht x)

end Approach

theorem approach_of_strength (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2)
    (hβ : ∀ n, 0 < β n) (ht : Tendsto α atTop (𝓝 2))
    (hκ : Tendsto (fun n => NonlinearEW.g (α n) (strength (α n) (β n))) atTop (𝓝 g)) :
    Approach α β (fun n => NonlinearEW.g (α n) (strength (α n) (β n))) g := by
  refine ⟨fun n => zero_lt_one.trans (hα n),h₂,hβ,fun n => ?_,fun n => ?_,ht,hκ⟩
  · exact div_pos (strength_pos (hα n) (hβ n)) (sq_pos_of_pos (sub_pos.mpr (h₂ n)))
  · exact (div_mul_cancel₀ (strength (α n) (β n))
      (sq_pos_of_pos (sub_pos.mpr (h₂ n))).ne').symm

include hN in
/-- The one-point limit at arbitrary positive spacetime points, with varying strength. -/
theorem point_lognormal (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2))
    (hκ : Tendsto (fun n => NonlinearEW.g (α n) (strength (α n) (β n))) atTop (𝓝 g))
    (hg : g ∈ Ioo 0 critical) (q : SpaceTime 2) (hq : 0 < q.1) :
    TendstoInDistribution (fun n => Profile.flat.full (N n) (α n) (β n) q) atTop
      (fun z : ℝ => exp (√(A (g/(4*π)))*z - A (g/(4*π))/2)) P (gaussianReal 0 1) :=
  (approach_of_strength hα h₂ hβ ht hκ).point_law hN hg hq q.2

end NonlinearEW.Ordered
