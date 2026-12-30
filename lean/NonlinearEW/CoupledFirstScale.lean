import NonlinearEW.CoupledFirstNoise

/-!
# Variance and covariance of the two small-mark integrals

The signed stable input uses the canonical cap at normalized mark 1.
The one-vertex chaos uses the strict cap. The covariance takes the
smaller of the two caps, with no assumption on their ordering.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}

def ratio (α β κ : ℝ) := normalizer α β κ / noiseScale α

def fraction (α β L b : ℝ) := (β * L) ^ (2-α) * exp (-(2*b))

def loss (B : Test 2) (α β κ L b : ℝ) :=
  Real.sqrt ((B.variance:ℝ) *
    (fraction α β L b + 1 - 2 * min (fraction α β L b / ratio α β κ) (ratio α β κ))) +
  2 * ((∫ q, |B.val q|) * ((2-α)/(α-1)))

lemma kappa_pos (h : Setup α β κ L b) (ha : 1 < α) : 0 < κ := by
  have hh := mul_pos (zero_lt_one.trans ha) (Real.rpow_pos_of_pos h.beta α)
  rw [h.coupling] at hh
  exact pos_of_mul_pos_left hh (sq_nonneg _)

lemma normalizer_pos (h : Setup α β κ L b) (ha : 1 < α) :
    0 < normalizer α β κ :=
  mul_pos (inv_pos.mpr (sqrt_pos_of_pos (mul_pos (kappa_pos h ha) h.tau))) h.beta

lemma cutoff_pos (ha : 1 < α) (hb : α < 2) : 0 < Stein.cutoff α :=
  inv_pos.mpr (noiseScale_pos ha hb)

lemma normalizer_sq (h : Setup α β κ L b) (ha : 1 < α) :
    normalizer α β κ ^ 2 * mass α (cap α L b) = fraction α β L b := by
  have ht := h.tau
  have hk := kappa_pos h ha
  have hα := zero_lt_one.trans ha
  have hL := large_pos h
  have he : β ^ 2 = (κ * (2-α)^2 / α) * β ^ (2-α) := by
    rw [← h.coupling,mul_div_cancel_left₀ _ hα.ne',← Real.rpow_add h.beta,
      add_sub_cancel,Real.rpow_two]
  have hv : cap α L b ^ (2-α) = L^(2-α) * exp (-(2*b)) := by
    rw [cap,fromLog,Real.mul_rpow hL.le (exp_pos _).le,← Real.exp_mul,neg_mul,
      div_mul_cancel₀ _ ht.ne']
  rw [normalizer,mul_pow,inv_pow,sq_sqrt (mul_pos hk ht).le,he,mass,hv,
    fraction,Real.mul_rpow h.beta.le hL.le]
  field_simp

lemma canonical_sq (ha : 1 < α) (hb : α < 2) :
    noiseScale α ^ 2 * mass α (Stein.cutoff α) = 1 := by
  have hh := Stein.inverse_power ha hb 2
  rw [Nat.cast_ofNat] at hh
  rw [mass,mul_left_comm,hh]
  have ht := sub_pos.mpr hb
  have hα := zero_lt_one.trans ha
  field_simp

lemma mass_min (ha : 1 < α) (hb : α < 2) (hl : 0 < l) (hL : 0 < L) :
    mass α (min l L) = min (mass α l) (mass α L) := by
  have h₀ := (div_pos (zero_lt_one.trans ha) (sub_pos.mpr hb)).le
  unfold mass
  rcases le_total l L with h|h
  · rw [min_eq_left h,min_eq_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le h (sub_pos.mpr hb).le) h₀ :
        mass α l ≤ mass α L)]
  · rw [min_eq_right h,min_eq_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le h (sub_pos.mpr hb).le) h₀ :
        mass α L ≤ mass α l)]

lemma scale_cross (h : Setup α β κ L b) (ha : 1 < α) :
    normalizer α β κ * noiseScale α * mass α (min (cap α L b) (Stein.cutoff α)) =
      min (fraction α β L b / ratio α β κ) (ratio α β κ) := by
  have hc := normalizer_pos h ha
  have hd := noiseScale_pos ha h.upper
  rw [mass_min ha h.upper (cap_pos h) (cutoff_pos ha h.upper),
    mul_min_of_nonneg _ _ (mul_pos hc hd).le]
  congr 1
  · rw [← normalizer_sq h ha,ratio]
    field_simp
  · calc
      _ = ratio α β κ * (noiseScale α ^ 2 * mass α (Stein.cutoff α)) := by
        unfold ratio
        field_simp
      _ = _ := by rw [canonical_sq ha h.upper,mul_one]

theorem norm_difference (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (ha : 1 < α) (hB : supported T B) :
    ‖normalizer α β κ • smallIntegral hN B T ha h.upper (cap_pos h) -
      noiseScale α • smallIntegral hN B T ha h.upper (cutoff_pos ha h.upper)‖ =
      Real.sqrt ((B.variance:ℝ) *
        (fraction α β L b + 1 - 2 * min (fraction α β L b / ratio α β κ) (ratio α β κ))) := by
  have he (r : ℝ) (hr : 0 < r) {K : ℝ} (hK : 0 < K) :
      ‖r • smallIntegral hN B T ha h.upper hK‖^2 =
        (B.variance:ℝ) * (r^2 * mass α K) := by
    rw [norm_smul,mul_pow,Real.norm_of_nonneg hr.le,small_norm hN hB]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _),norm_sub_sq_real,
    he _ (normalizer_pos h ha),he _ (noiseScale_pos ha h.upper),
    normalizer_sq h ha,canonical_sq ha h.upper,real_inner_smul_left,real_inner_smul_right,
    small_pair hN hB,← scale_cross h ha]
  congr 1
  ring

end NonlinearEW.CoupledFirst
