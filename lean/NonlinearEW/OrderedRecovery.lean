import NonlinearEW.OrderedCapture

/-!
# Approximation of the full point field in L¹

A single finite choice of the block parameters suffices for any
prescribed accuracy along the given sequence.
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
open NonlinearEW.White (Profile)
open IndependentArray (logLaw)
variable {ε B : ℝ} {f : ℝ → ℝ}

section
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {X Y Z : Ξ → ℝ}

lemma l1_of_square (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) (hε : 0 < ε)
    (he : v μ (fun ω => Y ω - Z ω) ≤ ε^2) :
    (∫ ω, |Y ω - Z ω| ∂μ) ≤ ε := by
  have hl : MemLp (fun ω => Y ω - Z ω) 2 μ := hy.sub hz
  exact Positive.Normal.integral_abs_le (hl.integrable (by norm_num)) hl.integrable_sq hε he

omit [IsProbabilityMeasure μ] in
lemma l1_transfer (hx : Integrable X μ) (hy : Integrable Y μ) (hz : Integrable Z μ)
    (hε : 0 < ε) (he : (∫⁻ ω, ‖Y ω - X ω‖ₑ ∂μ) ≤ ENNReal.ofReal ε)
    (hf : (∫ ω, |Y ω - Z ω| ∂μ) ≤ ε) :
    (∫ ω, |X ω - Z ω| ∂μ) ≤ 2*ε := by
  have hi : (∫ ω, |Y ω - X ω| ∂μ) ≤ ε := by
    simp_rw [← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp
      ((ofReal_integral_norm_eq_lintegral_eNorm (hy.sub hx)).trans_le he)
  refine (integral_mono (hx.sub hz).abs ((hy.sub hx).abs.fun_add (hy.sub hz).abs)
    (fun ω => ?_)).trans ?_
  · change |X ω - Z ω| ≤ |Y ω - X ω| + |Y ω - Z ω|
    rw [abs_sub_comm (Y ω) (X ω)]
    exact abs_sub_le _ _ _
  rw [integral_add (hy.sub hx).abs (hy.sub hz).abs,two_mul]
  exact add_le_add hi hf

end

namespace Approach

theorem recovery (hg : g ∈ Ioo 0 critical) (s : Safe g t G ρ M) (x : Plane) (m : ℕ)
    (hε : 0 < ε) (he : U (g/(4*π)) - exp (captured g K b m) < ε^2) :
    ∀ᶠ n in atTop,
      (∫ ω, |Profile.flat.full (N n) (α n) (β n) (t,x) ω -
        productOf (tests D h hN x m n) (depth α n) ω| ∂P n) ≤ 2*ε := by
  filter_upwards [h.arranged D,h.eventually_safe s,
    (h.loss_limit D hN hg x m G ρ).eventually_lt_const he,
    (h.approximation_limit s).eventually_lt_const hε] with n ha ⟨hr,hd⟩ hl hu
  rw [loss,h.tests_eq D hN x m ha] at hl
  rw [h.tests_eq D hN x m ha]
  have hv := (ha.point_product (hN n) hd hr x m (depth α n)).trans hl.le
  obtain ⟨-,hy,-,he,-⟩ := hd.point_approx (hN n) Profile.flat x
  have hz := (ha.product_square (hN n) x m (depth α n)).1
  have hx := Profile.flat.full_int (q:=(t,x)) (hN n) hd.alpha
    (h.beta n).le D.horizon.le
  rw [show Profile.flat.val (t,x) = 1 by rfl,one_mul,globalCap_scale (h.beta n)] at he
  exact l1_transfer hx (hy.integrable (by norm_num)) (hz.integrable (by norm_num)) hε
    (he.trans (ENNReal.ofReal_le_ofReal hu.le)) (l1_of_square hy hz hε hv)

end Approach

def testLog (f : ℝ → ℝ) (V : ℝ) :=
  ∫ x, f (logLaw V x) ∂gaussianReal 0 1

lemma UnitTest.log_continuous (hf : UnitTest f B) : Continuous (testLog f) := by
  refine continuous_iff_continuousAt.mpr fun V => ?_
  exact tendsto_integral_filter_of_dominated_convergence
    (μ:=gaussianReal 0 1) (F:=fun W x => f (logLaw W x)) (f:=fun x => f (logLaw V x))
    (l:=𝓝 V) (fun _ => B)
    (Eventually.of_forall fun W => (hf.lip.continuous.measurable.comp
      (show Measurable (logLaw W) by unfold logLaw; fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans
      (hf.bound _)) (integrable_const _)
    (ae_of_all _ fun x => (hf.lip.continuous.comp
      (show Continuous (fun W => logLaw W x) by unfold logLaw; fun_prop)).tendsto V)

lemma choose_capture (hf : UnitTest f B) (hg : g ∈ Ioo 0 critical) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ b : ℝ, 0 < b ∧
      U (g/(4*π)) - exp (captured g K b m) < ε^2 ∧
      |testLog f (captured g K b m) - testLog f (A (g/(4*π)))| < ε := by
  let V := A (g/(4*π))
  let W := {w : ℝ | U (g/(4*π)) - exp w < ε^2 ∧ |testLog f w - testLog f V| < ε}
  refine captured_near hg (V:=W) ?_
  have hc : Continuous (fun w => U (g/(4*π)) - exp w) := by fun_prop
  have hs := (hc.tendsto V).eventually_lt_const
    (show U (g/(4*π)) - exp V < ε^2 by rw [show exp V = U _ from rfl,sub_self]; positivity)
  have ht := Metric.tendsto_nhds.mp (hf.log_continuous.tendsto V) ε hε
  refine (hs.and ht).mono fun w hw => ?_
  exact ⟨hw.1,by simpa only [Real.dist_eq] using hw.2⟩

end NonlinearEW.Ordered
