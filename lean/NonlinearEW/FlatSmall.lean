import NonlinearEW.FlatRates

open MeasureTheory ProbabilityTheory StablePAM Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

private theorem rescale {a x F : ℝ} (ha : 1 < a) (hb : a < 2) (hx : 0 < x) (hf : 0 ≤ F) :
    (F * (x ^ (1 - (2-a)/(2*a)) * correction a ^ (1/2:ℝ))) ^ (1/mid a) / (2-a) =
    (F * ((x / (2-a)^2) ^ (1 - (2-a)/(2*a)) *
      correction a ^ ((1:ℝ)/2 + (2-a)/2))) ^ (1/mid a) := by
  have ht := sub_pos.mpr hb
  have h0 := zero_lt_one.trans ha
  have hp := h0.trans (mid_left hb)
  have hc : 0 < correction a := Real.rpow_pos_of_pos ht _
  have he : 2 * (1 - (2-a)/(2*a)) - mid a = (-(2-a)/a) * ((2-a)/2) := by
    unfold mid
    field_simp
    ring
  have hr : ((2-a)^2) ^ (1 - (2-a)/(2*a)) =
      (2-a) ^ mid a * (correction a ^ ((2-a)/2)) := by
    unfold correction
    rw [← Real.rpow_mul ht.le, ← he, Real.rpow_sub ht, ← Real.rpow_natCast_mul ht.le]
    push_cast
    exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht (mid a)).ne').symm
  have heq : F * ((x / (2-a)^2) ^ (1 - (2-a)/(2*a)) *
      correction a ^ ((1:ℝ)/2 + (2-a)/2)) =
      F * (x ^ (1 - (2-a)/(2*a)) * correction a ^ (1/2:ℝ)) / (2-a) ^ mid a := by
    rw [Real.div_rpow hx.le (sq_nonneg _), hr, Real.rpow_add hc]
    have h1 := Real.rpow_pos_of_pos ht (mid a)
    have h2 := Real.rpow_pos_of_pos hc ((2-a)/2)
    field_simp
  rw [heq, Real.div_rpow (by positivity) (Real.rpow_nonneg ht.le _), one_div (mid a),
    Real.rpow_rpow_inv ht.le hp.ne']

variable {α β : ℕ → ℝ}

private theorem weak_of_small (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n)) / (2 - α n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0) := by
  have ht := hg.mul ((h.const_sub 2).pow 2)
  rw [zero_mul] at ht
  exact ht.congr fun n => div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr (hb n)).ne')

theorem comparison_small (D : Data) (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
    (hβ : ∀ n, 0 < β n) (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n)) / (2 - α n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => 2 * D.oneCost (α n) (β n) (mid (α n)) / fluctScale (α n) (β n) /
      (2-α n)) atTop (𝓝 0) := by
  have hw := weak_of_small hb h hg
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (2:ℝ)) := by
    simpa only [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have hτ := h.const_sub 2
  have hpow := (scale_limit hb h hw).rpow (h.sub_const 1) (Or.inr (by norm_num))
  have hlin := ((tendsto_const_nhds (x:=((∫ x, ‖D.o.terminal x‖) * 4 * D.o.time * D.o.C))).div
    (h.sub_const 1) (by norm_num)).mul hpow
  have hE := (hτ.div (h.const_mul 2) (by norm_num)).const_sub 1
  have hh := hg.rpow hE (Or.inr (by norm_num))
  have hadj := (correction_limit hb h).rpow ((hτ.div_const 2).const_add ((1:ℝ)/2))
    (Or.inl (by norm_num))
  have htop := ((D.testFactor_limit h).mul (hh.mul hadj)).rpow
    ((tendsto_const_nhds (x:=(1:ℝ))).div hm (by norm_num)) (Or.inr (by norm_num))
  have ht := (hlin.add htop).const_mul 2
  norm_num at ht
  apply ht.congr'
  filter_upwards [beta_small ha (strength_limit hb h hw)] with n hn
  have hp0 := (zero_lt_one.trans (ha n)).trans (mid_left (hb n))
  have hn' := D.o.nn
  have hc := D.o.pos
  have hl : 0 ≤ ∫ x, ‖D.o.terminal x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hf : 0 ≤ D.testFactor (α n) := by
    unfold Data.testFactor factor
    positivity [heatChaosHp_pos (d:=2) hp0]
  rw [mul_div_assoc 2, mul_div_assoc 2, D.oneCost_eq (ha n) (hb n) (hβ n) hn, add_div,
      rescale (ha n) (hb n) (g_pos (hb n) (strength_pos (ha n) (hβ n))) hf]
  have htau := sub_pos.mpr (hb n)
  simp only [Real.norm_eq_abs, one_div (mid (α n))]
  unfold fluctScale
  field_simp
  rfl

/-- The equivalent coupling condition in Corollary 4.2. -/
theorem small_iff (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => g (α n) (strength (α n) (β n)) / (2 - α n)^2) atTop (𝓝 0) ↔
    Tendsto (fun n => β n / (2 - α n)^2) atTop (𝓝 0) := by
  have hc := (correction_limit hb h).rpow h (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hc
  have he (n : ℕ) : g (α n) (strength (α n) (β n)) / (2 - α n)^2 =
      (α n * (β n / (2-α n)) ^ α n / (2-α n)^2) * correction (α n) ^ α n := by
    have ht := sub_pos.mpr (hb n)
    have h0 := zero_lt_one.trans (ha n)
    unfold g strength correction
    rw [← Real.rpow_mul ht.le, div_mul_cancel₀ _ h0.ne', show -(2-α n) = α n-2 by ring,
      Real.rpow_sub ht, Real.rpow_two, Real.div_rpow (hβ n).le ht.le]
    have hp := Real.rpow_pos_of_pos ht (α n)
    field_simp
  have hw := weak_iff ha hb (fun n => div_pos (hβ n) (sub_pos.mpr (hb n))) h
  simp only [div_div, ← sq] at hw
  constructor
  · intro hg
    have hl := hg.div hc one_ne_zero
    rw [zero_div] at hl
    apply hw.mp
    refine hl.congr fun n => ?_
    have hp : 0 < correction (α n) := Real.rpow_pos_of_pos (sub_pos.mpr (hb n)) _
    simp only [Pi.div_apply]
    rw [he, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hp _).ne']
  · intro hr
    have hl := (hw.mpr hr).mul hc
    rw [zero_mul] at hl
    exact hl.congr fun n => (he n).symm

theorem wasserstein_small (D : Probe)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n)) / (2 - α n)^2) atTop (𝓝 0))
    (hv : 0 < D.data.o.asTest.variance) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (c * (2-α n)) ≤ wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ∧
      wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤ ENNReal.ofReal (C * (2-α n)) := by
  let v := D.data.o.asTest.variance
  have hv' : 0 < gaussianGap v := gaussianGap_pos hv
  have hc := cost_limit ha hb hβ h D.ht (weak_of_small hb h hg)
  rw [mul_zero] at hc
  have he := comparison_small D.data ha hb hβ h hg
  refine ⟨gaussianGap v / 2, |D.steinCost| + 1, half_pos hv', by positivity, ?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    h.eventually (lt_mem_nhds (show (3:ℝ)/2 < 2 by norm_num)),
    he.eventually (gt_mem_nhds (half_pos hv')), he.eventually (gt_mem_nhds zero_lt_one)] with n hn hn' e₁ e₂
  have ht := sub_pos.mpr (hb n)
  have h₁ := (div_lt_iff₀ ht).mp e₁
  have h₂ := (div_lt_iff₀ ht).mp e₂
  have hp := mid_left (hb n)
  have hq := mid_right (hb n)
  constructor
  · rw [← D.normalization]
    let Y := D.data.normalized (N n) (α n) (β n)
    have hm : Measurable Y := D.data.normalized_meas
    have hi := D.data.normalized_int (hN n) (ha n) (hb n) (hβ n).le
    have : IsProbabilityMeasure ((P n).map Y) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have hi' : Integrable (fun x => x) ((P n).map Y) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hi
    obtain ⟨X,hX,hcf⟩ := exists_integral D.data.o.asTest (hN n) (ha n) (hb n)
    have hd := D.data.affine_bound D.affine (hN n) (ha n) (hβ n) hp hq hn.le hX
    have hη := (integral_nonneg (fun _ => abs_nonneg _)).trans hd
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (perturbed_wasserstein_lower D.data.o.asTest (ha n) (hb n) v hi' hη ?_)
    · linarith only [h₁]
    · intro u
      rw [← hcf, norm_sub_rev]
      exact (characteristic_distance hm hX.meas (hi.sub hX.int) u).trans
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  · refine (wasserstein_bound D (hN n) hn'.le hp hq (hβ n) hn.le hv).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [add_mul, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le) h₂.le

end NonlinearEW.Flat
