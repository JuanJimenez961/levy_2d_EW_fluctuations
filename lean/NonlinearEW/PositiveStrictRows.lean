import NonlinearEW.PositiveStrictMask

/-!
# Exact logarithmic measures on the strict restriction
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

def Reads (n : ℕ) (F : Row → ℝ≥0∞) : Prop :=
  ∀ p q, (∀ i < n, p i = q i) → F p = F q

theorem row_weight_offsets {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {w : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} {c : ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) (hz : w 0 = 0)
    (h : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ x, w x * g (f x) ∂μ) = c * ∫⁻ y, g y ∂ν)
    (n : ℕ) {F : Row → ℝ≥0∞} (hF : Measurable F) (hR : Reads n F) :
    (∫⁻ p, (∏ i ∈ range n, w (p i)) * F (fun i => f (p i)) ∂rowLaw μ n) =
      c ^ n * ∫⁻ q, F q ∂rowLaw ν n := by
  let f₀ (x : ℝ) := if x = 0 then (0:ℝ) else f x
  have hm : Measurable f₀ := Measurable.ite (measurableSet_singleton _) measurable_const hf
  have hh (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, w x * g (f₀ x) ∂μ) = ∫⁻ y, g y ∂c • ν := by
    rw [lintegral_smul_measure,smul_eq_mul,← h _ hg]
    exact lintegral_congr fun x => by by_cases hx : x = 0 <;> simp [hx,hz,f₀]
  rw [← row_scalar c n hF, ← row_weight_map hw hm (by simp [f₀]) hh n hF]
  exact lintegral_congr fun p => by
    by_cases hp : ∀ i < n, p i ≠ 0
    · rw [hR (fun i => f (p i)) (fun i => f₀ (p i)) (fun i hi => by simp [f₀,hp i hi])]
    · push Not at hp
      obtain ⟨i,hi,hz'⟩ := hp
      rw [prod_eq_zero (mem_range.mpr hi) (show w (p i) = 0 by rw [hz',hz]),zero_mul,zero_mul]

def strictGap (τ b : ℝ) : ℝ → ℝ≥0∞ :=
  (Set.Ioc 0 (fromLog τ 1 b)).indicator (fun d => ENNReal.ofReal d⁻¹)

def strictSize (τ M b : ℝ) : ℝ → ℝ≥0∞ :=
  {v | 2*b ≤ vertical τ M v}.indicator ENNReal.ofReal

@[fun_prop] theorem strictGap_meas (τ b : ℝ) : Measurable (strictGap τ b) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

@[fun_prop] theorem strictSize_meas (τ M b : ℝ) : Measurable (strictSize τ M b) :=
  Measurable.indicator (by fun_prop) (measurableSet_le measurable_const
    (by unfold vertical; fun_prop))

theorem strictSize_substitution (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (hb : 0 ≤ b)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, strictSize (2-α) M b v * f (vertical (2-α) M v - 2*b)
        ∂sizes α (κ*(2-α)^2) M) =
      ENNReal.ofReal (κ*(2-α)*M^(2-α)) * ENNReal.ofReal (exp (-(2*b))) * ∫⁻ y, f y ∂marks := by
  let g := (Set.Ici (2*b)).indicator (fun y => f (y - 2*b))
  have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ici
  have he (v : ℝ) : strictSize (2-α) M b v * f (vertical (2-α) M v - 2*b) =
      ENNReal.ofReal v * g (vertical (2-α) M v) := by
    by_cases h : 2*b ≤ vertical (2-α) M v <;> simp [strictSize,g,h]
  simp_rw [he]
  rw [logarithmic_size ha hk hM hg,show g = _ from rfl,lintegral_indicator measurableSet_Ici,
    marks_residual (by positivity) hf,← mul_assoc]

theorem strictGap_substitution (hτ : 0 < τ) (b : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ d, strictGap τ b d * f (vertical τ 1 d - b)) =
      ENNReal.ofReal τ⁻¹ * ∫⁻ x in Set.Ici 0, f x := by
  have he (d : ℝ) : strictGap τ b d * f (vertical τ 1 d - b) =
      (Set.Ioc 0 (fromLog τ 1 b)).indicator
        (fun d => ENNReal.ofReal d⁻¹ * f (vertical τ 1 d - b)) d := by
    by_cases h : d ∈ Set.Ioc 0 (fromLog τ 1 b) <;> simp [strictGap,h]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioc, ← logarithmic_gap hτ (fromLog_pos zero_lt_one τ b)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun d hd => ?_
  have hd' := hd.1
  have hp := fromLog_pos zero_lt_one τ b
  have he : height τ d (fromLog τ 1 b) = vertical τ 1 d - b := by
    rw [height,max_eq_right (Real.log_nonneg ((one_le_div hd').mpr hd.2)),
      Real.log_div hp.ne' hd'.ne',fromLog,one_mul,Real.log_exp,vertical,
      Real.log_div one_ne_zero hd'.ne',Real.log_one]
    field_simp
    ring
  rw [he]

theorem strictGaps_row (hτ : 0 < τ) (b : ℝ) (n : ℕ)
    {F : Row → ℝ≥0∞} (hF : Measurable F) (hR : Reads n F) :
    (∫⁻ δ, (∏ i ∈ range n, strictGap τ b (δ i)) * F (offsets τ 1 b δ) ∂rowLaw volume n) =
      ENNReal.ofReal τ⁻¹ ^ n * ∫⁻ x, F x ∂rowLaw (volume.restrict (Set.Ici 0)) n :=
  row_weight_offsets (strictGap_meas τ b) (f := fun d => vertical τ 1 d - b)
    (by unfold vertical; fun_prop) (by simp [strictGap])
    (fun f _ => strictGap_substitution hτ b f) n hF hR

theorem strictSizes_row (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (hb : 0 ≤ b)
    (n : ℕ) {F : Row → ℝ≥0∞} (hF : Measurable F) (hR : Reads n F) :
    (∫⁻ v, (∏ i ∈ range n, strictSize (2-α) M b (v i)) * F (offsets (2-α) M (2*b) v)
      ∂rowLaw (sizes α (κ*(2-α)^2) M) n) =
      (ENNReal.ofReal (κ*(2-α)*M^(2-α)) * ENNReal.ofReal (exp (-(2*b)))) ^ n *
        ∫⁻ y, F y ∂rowLaw marks n :=
  row_weight_offsets (strictSize_meas (2-α) M b) (f := fun v => vertical (2-α) M v - 2*b)
    (by unfold vertical; fun_prop) (by simp [strictSize,indicator])
    (fun _ hf => strictSize_substitution ha hk hM hb hf) n hF hR

end NonlinearEW.Positive
