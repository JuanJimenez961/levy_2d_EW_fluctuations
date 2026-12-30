import NonlinearEW.OrderedMultiplicative

/-!
# Recovery of the point variance by separated blocks

For fixed block parameters, the two product terms in the point
comparison have a common limit. Their difference from the point
second-moment bound is precisely the uncaptured part of the series.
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

structure Safe (g t G ρ M : ℝ) : Prop where
  horizon : 0 < t
  upper : g < G
  margin : 0 < ρ
  subcritical : G*exp ρ < critical
  size : 1 ≤ M
  cap : minimumCap t G ≤ t*M

theorem safe_exists (hg : g ∈ Ioo 0 critical) (ht : 0 < t) :
    ∃ G ρ M, Safe g t G ρ M := by
  obtain ⟨G,hG,hG'⟩ := exists_between hg.2
  have hc := ((continuous_const (y:=G)).mul Real.continuous_exp).continuousWithinAt
    (x:=0) (s:=Ioi 0) |>.tendsto
  rw [Pi.mul_apply,Real.exp_zero,mul_one] at hc
  obtain ⟨ρ,hρ,hρ'⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hc.eventually_lt_const hG')).exists
  exact ⟨G,ρ,max 1 (minimumCap t G/t),ht,hG,hρ,hρ',le_max_left _ _,
    (div_le_iff₀' ht).mp (le_max_right _ _)⟩

namespace Approach

theorem array (x : Plane) (m : ℕ) :
    IndependentArray P (tests D h hN x m) (depth α) (captured g K b m) := by
  refine ⟨h.tests_meas D hN x m,?_,?_,h.variance D hN x m,h.fourth D hN x m⟩
  · filter_upwards [h.arranged D] with n ha
    rw [h.tests_eq D hN x m ha]
    exact ha.row_centered _ x m
  · filter_upwards [h.arranged D] with n ha
    rw [h.tests_eq D hN x m ha]
    exact ha.row_independent _ x m

include h

theorem eventually_safe (s : Safe g t G ρ M) :
    ∀ᶠ n in atTop, Region (κ n) (t*M) (duration α n) t G ρ ∧
      AdmissibleData (α n) (β n) (globalCap (β n) M t) t t (κ n) G := by
  filter_upwards [h.tau_right.eventually (Positive.region_eventually s.horizon s.subcritical),
    h.tau_right.eventually (Positive.fixed_cap_eventually s.margin (t*M)),
    h.parameter.eventually_lt_const s.upper] with n hn hm hk
  have hr := hn (κ n) (t*M) (h.strength n) hk.le
    ((le_max_left _ _ : 1 ≤ minimumCap t G).trans s.cap) hm
  exact ⟨hr,admissible_of_region (ρ:=ρ) (by rw [globalCap_scale (h.beta n)]; exact hr)
    (h.beta n) (by rw [globalCap_scale (h.beta n)]; exact s.cap) s.horizon le_rfl
    (h.coupling n)⟩

theorem approximation_limit (s : Safe g t G ρ M) :
    Tendsto (fun n => approximationRate .point (α n) (κ n) (t*M) t) atTop (𝓝 0) := by
  have hp := (tendsto_const_nhds (x:=t*M)).rpow (h.index.const_sub 1)
    (Or.inl (mul_pos s.horizon (zero_lt_one.trans_le s.size)).ne')
  have he := ((h.parameter.const_mul (16 * Positive.badConstant 0 t + 4*(1+t))).mul hp).mul
    h.tau_zero
  simpa only [approximationRate,Positive.signedFactor,reduceCtorEq,ite_false,duration,mul_zero]
    using he

theorem second_limit (hg : g ∈ Ioo 0 critical) (M t G ρ : ℝ) :
    Tendsto (fun n => secondError (κ n) (t*M) (duration α n) t G ρ)
      atTop (𝓝 (U (g/(4*π)))) := by
  have hu := (Positive.hasDerivAt_U (subcritical hg)).continuousAt.tendsto.comp
    (h.parameter.div_const (4*π))
  simpa only [Function.comp_def,secondError,mul_zero,add_zero] using hu.add
    ((h.parameter.const_mul (Positive.pointCorrection G ρ t (t*M))).mul h.tau_zero)

omit h in
def loss (h : Approach α β κ g) (D : Design t M K b)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (x : Plane) (m : ℕ) (G ρ : ℝ) (n : ℕ) :=
  secondError (κ n) (t*M) (duration α n) t G ρ +
    vProduct (P n) (tests D h hN x m n) 1 (depth α n) -
    2 * (passRate (duration α n) b *
      vProduct (P n) (tests D h hN x m n) (passRate (duration α n) b ^ m) (depth α n))

theorem loss_limit (hg : g ∈ Ioo 0 critical) (x : Plane) (m : ℕ) (G ρ : ℝ) :
    Tendsto (h.loss D hN x m G ρ) atTop (𝓝 (U (g/(4*π)) - exp (captured g K b m))) := by
  have ha := h.array D hN x m
  have hv := ha.vProduct_limit (Eventually.of_forall fun _ => zero_le_one) tendsto_const_nhds
  have hd := (h.pass D.margin).pow m
  rw [one_pow] at hd
  have hv' := ha.vProduct_limit (Eventually.of_forall fun _ =>
    pow_nonneg (passRate_pos _ _).le m) hd
  have ht := ((h.second_limit hg M t G ρ).add hv).sub
    (((h.pass D.margin).mul hv').const_mul 2)
  rw [one_mul,show U (g/(4*π)) + exp (captured g K b m) - 2 * exp (captured g K b m) =
    U (g/(4*π)) - exp (captured g K b m) by ring] at ht
  exact ht

end Approach
end NonlinearEW.Ordered
