import NonlinearEW.CorrectionLinear
import NonlinearEW.FlatRates

/-!
# A two-frequency lower bound from the expansion of the characteristic function

The explicit coefficient depends only on the spatial test and observation time.
The proof applies to any sequence of laws. A coupling with finite transport cost
has an integrable difference, which suffices for the characteristic estimates.
-/
open MeasureTheory ProbabilityTheory StablePAM Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction

variable (D : Flat.Probe)

/-- The normalized remainder in the real characteristic-function expansion. -/
def frequencyError (μ : Measure ℝ) (τ g u : ℝ) : ℝ :=
  (((charFun μ u).re - Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)) /
    (u^2 * Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)) -
    (τ * (constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u) -
      (D.data.o.asTest.variance:ℝ)/(4*Real.pi) * g)) / (τ+g)

namespace Frequency

def amplitude := (D.data.o.asTest.variance:ℝ)/(4*Real.pi)

def separation := (D.data.o.asTest.variance:ℝ)/2 * Real.log 2

def total := 2*amplitude D + |constant D| + |constant D + separation D|

def multiplier (u : ℝ) := u / (u^2 * Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2))

def cap := max (multiplier D 1) (multiplier D 2)

def tolerance := amplitude D * separation D / (2*total D)

lemma cap_pos : 0 < cap D :=
  lt_of_lt_of_le (by unfold multiplier; positivity : 0 < multiplier D 1) (le_max_left _ _)

variable (hv : 0 < (D.data.o.asTest.variance:ℝ))
include hv

lemma amplitude_pos : 0 < amplitude D := by unfold amplitude; positivity

lemma separation_pos : 0 < separation D :=
  mul_pos (by positivity) (Real.log_pos (by norm_num))

lemma total_pos : 0 < total D := by
  have h := amplitude_pos D hv
  unfold total
  positivity

lemma tolerance_pos : 0 < tolerance D :=
  div_pos (mul_pos (amplitude_pos D hv) (separation_pos D hv))
    (mul_pos (by norm_num) (total_pos D hv))

lemma tolerance_identity :
    amplitude D*separation D - total D*tolerance D = total D*tolerance D := by
  have ht := total_pos D hv
  unfold tolerance
  field_simp
  ring

end Frequency

open Frequency

/-- An explicit positive multiple of the sum of the two scales. -/
def frequencyGap := tolerance D / cap D

theorem frequencyGap_pos (hv : 0 < (D.data.o.asTest.variance:ℝ)) : 0 < frequencyGap D :=
  div_pos (tolerance_pos D hv) (cap_pos D)

namespace Frequency
variable {μ : Measure ℝ} {τ g u w : ℝ}

lemma gaussian_real (u : ℝ) :
    (charFun (gaussianReal 0 D.data.o.asTest.variance) u).re =
      Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2) := by
  have he : charFun (gaussianReal 0 D.data.o.asTest.variance) u =
      (↑(Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)):ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [he,Complex.ofReal_re]

lemma test_bound (ht : 0 < τ) (hg : 0 ≤ g) (hu : 0 < u) (hm : multiplier D u ≤ cap D)
    (hw : 0 ≤ w)
    (hc : ‖charFun μ u - charFun (gaussianReal 0 D.data.o.asTest.variance) u‖ ≤ |u| * w)
    (he : |frequencyError D μ τ g u| ≤ tolerance D) :
    |τ * (constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u) - amplitude D * g| ≤
      cap D * w + tolerance D * (τ + g) := by
  have hr := (Complex.abs_re_le_norm _).trans hc
  rw [Complex.sub_re,gaussian_real,abs_of_pos hu] at hr
  let s := Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)
  let x := ((charFun μ u).re - s)/(u^2*s)
  let y := τ * (constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u) - amplitude D * g
  have hs : 0 < u^2*s := by unfold s; positivity
  have hx : |x| ≤ cap D * w := by
    rw [show |x| = |(charFun μ u).re - s| / (u^2*s) by
      rw [show x = _ from rfl,abs_div,abs_of_pos hs]]
    refine (div_le_div_of_nonneg_right hr hs.le).trans ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hm hw
  have hp := add_pos_of_pos_of_nonneg ht hg
  change |(x-y)/(τ+g)| ≤ _ at he
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  exact (show |y| = |x-(x-y)| by rw [sub_sub_cancel]).trans_le
    ((abs_sub _ _).trans (add_le_add hx he))

lemma cost_bound (hv : 0 < (D.data.o.asTest.variance:ℝ)) (ht : 0 < τ) (hg : 0 ≤ g)
    (hw : 0 ≤ w)
    (hc : ∀ u, ‖charFun μ u - charFun (gaussianReal 0 D.data.o.asTest.variance) u‖ ≤ |u| * w)
    (h₁ : |frequencyError D μ τ g 1| ≤ tolerance D)
    (h₂ : |frequencyError D μ τ g 2| ≤ tolerance D) :
    frequencyGap D * (τ+g) ≤ w := by
  have h1 := test_bound D ht hg zero_lt_one (le_max_left _ _) hw (hc 1) h₁
  have h2 := test_bound D ht hg (by norm_num : (0:ℝ) < 2) (le_max_right _ _) hw (hc 2) h₂
  rw [Real.log_one,mul_zero,add_zero] at h1
  have hh := Flat.two_frequencies (L:=separation D) (amplitude_pos D hv) h1 h2
  change (amplitude D * separation D - total D * tolerance D)*(τ+g) ≤ total D * cap D * w at hh
  rw [tolerance_identity D hv,mul_assoc,mul_assoc] at hh
  rw [frequencyGap,div_mul_eq_mul_div,div_le_iff₀ (cap_pos D),mul_comm w]
  exact le_of_mul_le_mul_left hh (total_pos D hv)

theorem row (hv : 0 < (D.data.o.asTest.variance:ℝ)) (ht : 0 < τ) (hg : 0 ≤ g)
    (h₁ : |frequencyError D μ τ g 1| ≤ tolerance D)
    (h₂ : |frequencyError D μ τ g 2| ≤ tolerance D) :
    ENNReal.ofReal (frequencyGap D * (τ+g)) ≤
      wassersteinOne μ (gaussianReal 0 D.data.o.asTest.variance) := by
  apply le_iInf
  rintro ⟨π,hμ,hG⟩
  change _ ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1-z.2| ∂π
  have : IsProbabilityMeasure (π.map Prod.snd) := by rw [hG]; infer_instance
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_of_map measurable_snd.aemeasurable
  by_cases hp : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1-z.2| ∂π) = ∞
  · rw [hp]
    exact le_top
  have hi : Integrable (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) π := by
    refine ⟨(measurable_fst.sub measurable_snd).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using lt_top_iff_ne_top.mpr hp
  have hi' : Integrable (fun z : ℝ × ℝ => |z.1-z.2|) π := hi.abs
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (cost_bound D hv ht hg (integral_nonneg fun _ => abs_nonneg _)
    (fun u => ?_) h₁ h₂)
  have hc := characteristic_distance measurable_fst measurable_snd hi u
  rw [hμ,hG] at hc
  exact hc

end Frequency

/-- The two first-order expansions imply a uniform positive lower coefficient.
The constant does not depend on the sequences or the choice of probability spaces. -/
theorem frequency_lower {μ : ℕ → Measure ℝ} {τ g : ℕ → ℝ}
    (hv : 0 < (D.data.o.asTest.variance:ℝ))
    (ht : ∀ n, 0 < τ n) (hg : ∀ n, 0 ≤ g n)
    (h₁ : Tendsto (fun n => frequencyError D (μ n) (τ n) (g n) 1) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => frequencyError D (μ n) (τ n) (g n) 2) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ENNReal.ofReal (frequencyGap D * (τ n + g n)) ≤
      wassersteinOne (μ n) (gaussianReal 0 D.data.o.asTest.variance) := by
  have he : |(0:ℝ)| < tolerance D := by rw [abs_zero]; exact tolerance_pos D hv
  filter_upwards [h₁.abs.eventually_lt_const he,h₂.abs.eventually_lt_const he] with n hn hn'
  exact Frequency.row D hv (ht n) (hg n) hn.le hn'.le

end NonlinearEW.Sharp.Correction
