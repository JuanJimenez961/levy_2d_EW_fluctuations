import NonlinearEW.ExpansionDifference

/-! Uniform integrability estimates for the retained kernel. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)

def probeCost (M : ℝ) := (1+D.bound) * (phiMass D * (2*M))

lemma probeCost_nn (h : 0 ≤ M) : 0 ≤ probeCost D M := by
  unfold probeCost
  positivity [bound_nn D,phiMass_nn D]

include hα h₂ ha hM hlim in
lemma probe_mid :
    (∫⁻ z, ‖q D α a b z‖ₑ ^ mid α ∂intensity 2 α) ≤
        ENNReal.ofReal (probeCost D M) := by
  have hp := hα.trans (mid_left h₂)
  have hp' := mid_right h₂
  have hc := zero_le_one.trans hM
  have hD := bound_nn D
  have hA : 1 ≤ 1+D.bound := le_add_of_nonneg_right hD
  have ht := sub_pos.mpr hp
  have hi := q_mark D hα h₂ ha.le hc hlim ht (by simpa using mid_left h₂)
  have hs : (2-α)/(mid α-1+1-α) = 2 := by
    rw [div_eq_iff (by unfold mid; linarith : mid α-1+1-α ≠ 0)]
    unfold mid
    ring
  have hm : M^(mid α-1+1-α) ≤ M := (Real.rpow_le_rpow_of_exponent_le hM
    (show mid α-1+1-α ≤ 1 by linarith)).trans_eq (Real.rpow_one M)
  have hu := hi.2
  rw [hs] at hu
  refine le_trans (b:=∫⁻ z, ENNReal.ofReal (1+D.bound) *
      ENNReal.ofReal (|q D α a b z| * mark α a b z.2.2 ^ (mid α-1)) ∂intensity 2 α) ?_ ?_
  · apply lintegral_mono
    intro z
    have hz := mark_nn hα h₂ ha.le b z.2.2
    have hw := abs_nonneg (q D α a b z)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg hw (zero_lt_one.trans hp).le,
        ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hq : |q D α a b z|^(mid α-1) ≤ (1+D.bound)*mark α a b z.2.2^(mid α-1) := by
      refine (Real.rpow_le_rpow hw ((q_bound D hα h₂ ha.le b z).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hz)) ht.le).trans ?_
      rw [Real.mul_rpow (by positivity) hz]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hA (by linarith)) (by positivity)
    have he : |q D α a b z|^mid α = |q D α a b z|^(mid α-1) * |q D α a b z| := by
      nth_rw 1 [← sub_add_cancel (mid α) 1]
      rw [Real.rpow_add_of_nonneg hw ht.le zero_le_one,Real.rpow_one]
    rw [he]
    exact (mul_le_mul_of_nonneg_right hq hw).trans_eq (by ring)
  · have hn : 0 ≤ᵐ[intensity 2 α] fun z => |q D α a b z| * mark α a b z.2.2 ^ (mid α-1) :=
      ae_of_all _ fun z => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mark_nn hα h₂ ha.le b z.2.2) _)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hi.1 hn,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num)) (phiMass_nn D)))
      (by positivity))


include hα h₂ hβ ha hb hmax in
lemma K_section (z : Z) :
    (∫⁻ y, ‖K D α β a b z y‖ₑ ^ mid α ∂intensity 2 α) ≤
      ‖q D α a b z‖ₑ ^ mid α * ENNReal.ofReal (cost α β (mid α) D.t) := by
  have hp := mid_left h₂
  have h₀ := (zero_lt_one.trans (hα.trans hp)).le
  by_cases hz : z.1 ∈ Ioo 0 D.t
  · simp only [K,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ h₀]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg h₀ eNorm_ne_top)]
    refine mul_le_mul' le_rfl ?_
    have h := link_budget hα hβ.le ha hb hmax hp (mid_right h₂)
      (z.1,z.2.1) hz.1.le hz.2.le
    refine le_trans ?_ ((le_mul_of_one_le_left' (show (1:ℝ≥0∞) ≤ 4 by norm_num)).trans h)
    exact lintegral_mono fun _ => ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le h₀
  · have hq : q D α a b z = 0 := by simp [q,Stein.product,Flat.Probe.phi,hz]
    simp [K,hq,ENNReal.zero_rpow_of_pos (zero_lt_one.trans (hα.trans hp))]

include hα h₂ hβ hδ hd in
lemma kept_square (ha : 0 ≤ a) (b : ℝ) (z y : Z) :
    ‖kept D α β a b δ z y‖ₑ^2 ≤
      ENNReal.ofReal (1+D.bound) * ‖K D α β a b z y‖ₑ ^ mid α := by
  have hh := (kept_bound D hα h₂ hβ ha b hδ z y).trans
    ((mul_le_of_le_one_right (bound_nn D) hd).trans (le_add_of_nonneg_left zero_le_one))
  simpa only [Real.one_rpow,mul_one] using Thin.section_power D
    (m:=1) (by simpa only [mul_one] using hh) zero_le_one (kept_le D α β a b δ z y)
    (hα.trans (mid_left h₂)) (mid_right h₂)

def kernelCost (M : ℝ) := (1+D.bound) * probeCost D M

lemma kernelCost_nn (h : 0 ≤ M) : 0 ≤ kernelCost D M :=
  mul_nonneg (by positivity [bound_nn D]) (probeCost_nn D h)

include hα h₂ hβ ha hb hM hlim hδ hd hmax in
lemma kept_energy :
    (∫⁻ z, ∫⁻ y, ‖kept D α β a b δ z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α) ≤
      ENNReal.ofReal (kernelCost D M * cost α β (mid α) D.t) := by
  refine le_trans (lintegral_mono fun z =>
    lintegral_mono (kept_square D hα h₂ hβ hδ hd ha.le b z)) ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (lintegral_mono (K_section D hα h₂ hβ ha hb hmax))).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (mul_le_mul' (probe_mid D hα h₂ ha hM hlim) le_rfl)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity [bound_nn D]),
    ENNReal.ofReal_mul (kernelCost_nn D (zero_le_one.trans hM))]
  rfl

end NonlinearEW.Sharp.Expansion
