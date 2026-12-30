import NonlinearEW.ExpansionFourth

/-! A quantitative Taylor expansion, uniform in the positive lower cutoff. -/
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

omit [IsProbabilityMeasure P] in
lemma even_bound {Y : Ω → ℝ} {n : ℕ} (hy : Measurable Y) (hn : Even n) (hC : 0 ≤ C)
    (hb : (∫⁻ ω, ‖Y ω‖ₑ^n ∂P) ≤ ENNReal.ofReal C) :
    Integrable (fun ω => Y ω ^ n) P ∧ (∫ ω, Y ω ^ n ∂P) ≤ C := by
  have h : Power P (n:ℝ) Y C := Power.of_lintegral hy (by positivity) hC
    (by simpa only [ENNReal.rpow_natCast] using hb)
  simpa only [Real.rpow_natCast, hn.pow_abs] using And.intro h.integ h.bound

def bandError (M C t δ c η : ℝ) :=
  t * (C * tripleCost D M * η ^ 2) +
  C * (4 * (testCost D M * (c * (c * 4))) + 2 * t ^ 2 * (testCost D M * c) +
    t * (4 * (phiMass D * M ^ 2 * (η ^ 2 / δ))) + t ^ 2 * (kernelCost D M * c) +
    fourthCost (kernelCost D M * c) (sideCost D M * c) (D.bound * δ))

variable {f d e k : ℝ → ℝ}

include hN hα h₂ hβ ha hb hM hlim hδ hd hmax in
theorem band_estimate (hc : cost α β (mid α) D.t ≤ 1/4)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : Smooth f d e C) (hf : ∀ x, |f x| ≤ C) (h' : Smooth d e k C) :
    t * |error P f d e (Y D N α β a b) (fun ω => J D α a b (N ω))
      (fun ω => double α (kept D α β a b δ) (N ω))| ≤
      bandError D M C t δ (cost α β (mid α) D.t) (fluctScale α β) := by
  have hw := cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le
  have hx := mul_nonneg (kernelCost_nn D (zero_le_one.trans hM)) hw
  have hu := mul_nonneg (sideCost_nn D M) hw
  have hv := mul_nonneg (bound_nn D) hδ.le
  have hl := kept_pair D hα h₂ hβ ha hb δ
  have hm := double_meas (N:=N) α hl.meas
  have hi := (hl.first hN).integrable hN
  have hX := kept_energy D hα h₂ hβ ha hb hM hlim hδ hd hmax
  have h₂' := even_bound hm (show Even 2 by decide) hx
    ((double_square hN hl (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)).trans_le hX)
  have h₄' := even_bound hm (show Even 4 by decide) (fourthCost_nn hx hu)
    (fourth hN hl hx hu hv hX (kept_sides D hα h₂ hβ ha hb hM hlim hδ hd hmax)
      (kept_bound D hα h₂ hβ ha.le b hδ))
  have hr := R_int D hN hα h₂ hβ.le ha hb
  have he := error_eq h hf (Y_int D hN hα h₂ hβ ha hb) (J_int D hN hα h₂ ha hb)
    hr (show Integrable (fun ω => double α (kept D α β a b δ) (N ω)) P from hi) h₂'.1
  have he' := rest_bound h (hα.trans (mid_left h₂)) (mid_right h₂).le ht ht'
    (Y:=Y D N α β a b) (J:=fun ω => J D α a b (N ω))
    (Z:=fun ω => double α (kept D α β a b δ) (N ω))
    (cubic_power D hN hα h₂ hβ ha hb hmax hM hlim hc)
    (R_power D hN hα h₂ hβ.le ha hb hmax hM hlim) (hr.sub hi).abs
    (lost_one D hN hα h₂ hβ ha hb hM hlim hδ) h₂'.1 h₂'.2 h₄'.1 h₄'.2
  have hz := tilted D hN hα h₂ hβ ha hb hM hlim h' h.bd
  rw [sub_eq_iff_eq_add.mp he,add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht.le).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hz ht.le) he'

end NonlinearEW.Sharp.Expansion
