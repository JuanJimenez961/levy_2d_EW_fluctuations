import NonlinearEW.BiasRemainder

/-! One choice of the test parameter works uniformly over the upper mark cutoff. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable {u v R c : ℝ} (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 2 ≤ M)
  (hl : M^(2-α) ≤ 2) (hu : 0 < u) (hs : 6*(variance D:ℝ)*u^2 ≤ 1)
  (hr : u*(R+R) ≤ 1) (hv : 0 < variance D)

def gain (c : ℝ) := min (drift D / 2) (c / 8)

def loss := thirdCost D + 12*tangentCost D 2

include hv in
lemma gain_pos (hc : 0 < c) : 0 < gain D c :=
  lt_min (by have := drift_pos D hv; positivity) (by positivity)

lemma loss_nn : 0 ≤ loss D :=
  add_nonneg (thirdCost_nn D) (mul_nonneg (by norm_num) (tangentCost_nn D (by norm_num)))

include hv in
lemma gain_le {t s B : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hB : 0 ≤ B) (hd : t ≤ s → c*s ≤ B) :
    gain D c * (t+s) ≤ drift D * t + 1/8 * B := by
  have h₁ : 2 * gain D c ≤ drift D := by
    linarith [show gain D c ≤ drift D / 2 from min_le_left _ _]
  rcases le_total t s with h|h
  · have h₂ : gain D c ≤ c/8 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right h₁ ht, mul_le_mul_of_nonneg_right h₂ (ht.trans h),
      mul_nonneg (drift_pos D hv).le ht, hd h]
  · linarith [mul_le_mul_of_nonneg_left h (gain_pos D hv hc).le,mul_le_mul_of_nonneg_right h₁ ht]

include hv in
lemma choose_parameter (hc : 0 < c) (R : ℝ) :
    ∃ u : ℝ, 0 < u ∧ 6*(variance D:ℝ)*u^2 ≤ 1 ∧ u*(R+R) ≤ 1 ∧
      u*loss D ≤ gain D c/2 := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e₁ := (h.pow 2).const_mul (6*(variance D:ℝ))
  have e₂ := h.mul_const (R+R)
  have e₃ := h.mul_const (loss D)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,zero_mul] at e₁ e₂ e₃
  have et : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ 6*(variance D:ℝ)*u^2 ≤ 1 ∧ u*(R+R) ≤ 1 ∧
      u*loss D ≤ gain D c/2 := by
    filter_upwards [self_mem_nhdsWithin, e₁.eventually_lt_const zero_lt_one,
      e₂.eventually_lt_const zero_lt_one,e₃.eventually_lt_const (half_pos (gain_pos D hv hc))]
      with u h₀ ha hb he
    exact ⟨h₀,ha.le,hb.le,he.le⟩
  exact et.exists

end NonlinearEW.Sharp.Bias
