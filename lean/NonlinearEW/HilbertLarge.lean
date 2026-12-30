import NonlinearEW.HilbertResidualRate

/-!
# The omitted high part of the linear Hilbert integral

At the band ceiling one needs just the first moment. The explicit answer
is proportional to the L¹ norm of the deterministic space-time kernel.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
open NonlinearEW.White
namespace Input

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}
  {w : ℝ → ℝ≥0∞} {u : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}
  (F : Input 2 H)

lemma mark_l1 (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) :
    (∫ z, ‖noiseScale α * (Ioi a).indicator id z‖ ∂levyMeasure α) =
      massTop α β a / fluctScale α β := by
  have hp := zero_lt_one.trans hα
  have h₁ := sub_pos.mpr hα
  have hs := noiseScale_pos hα h₂
  have he : (∫ z in Ioi a, z ∂levyMeasure α) = α/(α-1)*a^(1-α) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f:=fun z : ℝ => z)
      ((ae_restrict_mem (μ:=levyMeasure α) (measurableSet_Ioi (a:=a))).mono
        (fun z hz => (ha.trans hz).le))
      measurable_id.aestronglyMeasurable,lintegral_levy_large_one hα ha,
      ENNReal.toReal_ofReal (by positivity)]
  have hi (z) : ‖noiseScale α * (Ioi a).indicator id z‖ = noiseScale α * (Ioi a).indicator id z := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs.le
      (indicator_nonneg (fun x hx => (ha.trans hx).le) z))]
  simp_rw [hi]
  rw [integral_const_mul,integral_indicator measurableSet_Ioi]
  simp only [id_eq,he,← normalized_coupling hα h₂ hβ,massTop,fluctScale]
  ring

def largeCost (α β : ℝ) :=
  2 * ((∫ q, ‖F.val q‖) * (massTop α β (cutHeight β) / fluctScale α β))

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma large_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) :
    (∫⁻ ω, ‖F.cut α N (cutHeight β) ω‖ₑ ∂P) ≤ ENNReal.ofReal (F.largeCost α β) := by
  have hl := height_pos β
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (F.cut_int hN hα hl)]
  apply ENNReal.ofReal_le_ofReal
  refine (centered_l1_le hN (F.marked_meas α measurableSet_Ioi)
    (F.marked_above_int hα hl)).trans_eq ?_
  have hi := ((integrable_mark_above hα hl).const_mul (noiseScale α)).norm
  simp_rw [marked_norm,(Stein.separated F.int.norm hi).2,mark_l1 hα h₂ hβ hl]
  rfl

omit [InnerProductSpace ℝ H] [BorelSpace H] [CompleteSpace H] [SecondCountableTopology H] in
lemma largeCost_eq (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (h₁ : β ≤ 1) :
    F.largeCost α β =
      2 * ((∫ q, ‖F.val q‖) * ((2-α)/(α-1) * fluctScale α β^(α-1))) := by
  have hA := fluctScale_pos hα h₂ hβ
  have hs : fluctScale α β ^ α = strength α β / (2-α) :=
    scale_pow hα h₂ (strength_pos hα hβ).le
  rw [largeCost,mass_eq hβ h₁,Real.rpow_sub hA,Real.rpow_one,hs]
  have h := sub_pos.mpr h₂
  field_simp

section Limits

variable {α β : ℕ → ℝ}

omit [InnerProductSpace ℝ H] [BorelSpace H] [CompleteSpace H] [SecondCountableTopology H] in
theorem largeCost_limit (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    Tendsto (fun n => F.largeCost (α n) (β n)) atTop (𝓝 0) := by
  have hpow := (scale_limit h₂ h hg).rpow (h.sub_const 1) (Or.inr (by norm_num))
  have ht := ((((h.const_sub 2).div (h.sub_const 1) (by norm_num)).mul hpow).const_mul
    (∫ q, ‖F.val q‖)).const_mul 2
  rw [sub_self,zero_div,zero_mul,mul_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [beta_small ha (strength_limit h₂ h hg)] with n hn
  exact (F.largeCost_eq (ha n) (h₂ n) (hβ n) hn).symm

end Limits
end Input
end NonlinearEW.Hilbert
