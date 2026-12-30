import NonlinearEW.OrderedDuration

/-!
# Uniform transfer of a moment estimate across short parameter steps

A first-moment bound on the increment and a uniform bound at a larger
exponent give a common step size. The larger moment is allowed to
depend on the fixed band.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {x y r v D K M R : ℝ} {X Y : Ω → ℝ}

lemma power_transfer (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 1 < r) (hv : r < v) (hr' : r ≤ 2) (hR : 0 < R) :
    y^r ≤ (3/2:ℝ)*x^r + R^(r-v)*y^v + 6*R^(r-1)*|y-x| := by
  have h₁ := Real.rpow_nonneg hx r
  have h₂ := Real.rpow_nonneg hy v
  have h₃ := Real.rpow_pos_of_pos hR (r-v)
  have h₄ := Real.rpow_pos_of_pos hR (r-1)
  rcases le_total R y with h|h
  · have he : y^r ≤ R^(r-v)*y^v := by
      rw [← sub_add_cancel r v,Real.rpow_add (hR.trans_le h),sub_add_cancel]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR h (sub_nonpos.mpr hv.le)) h₂
    exact he.trans (by linarith [mul_nonneg (by positivity : 0 ≤ 6*R^(r-1)) (abs_nonneg (y-x))])
  rcases le_total y ((6/5)*x) with hyx|hyx
  · have he : y^r ≤ (3/2:ℝ)*x^r := by
      refine (Real.rpow_le_rpow hy hyx (zero_le_one.trans hr.le)).trans ?_
      rw [Real.mul_rpow (by norm_num) hx]
      refine mul_le_mul_of_nonneg_right ?_ h₁
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6/5) hr').trans ?_
      rw [Real.rpow_two]
      norm_num
    exact he.trans (by
      linarith [mul_nonneg h₃.le h₂,
        mul_nonneg (by positivity : 0 ≤ 6*R^(r-1)) (abs_nonneg (y-x))])
  · have he : y^r ≤ 6*R^(r-1)*|y-x| := by
      have h5 : y ≤ 6*|y-x| := by linarith [le_abs_self (y-x)]
      calc
        _ = y^(r-1) * y := by
          simpa only [sub_add_cancel,Real.rpow_one] using
            Real.rpow_add_of_nonneg hy (sub_nonneg.mpr hr.le) zero_le_one
        _ ≤ R^(r-1) * (6*|y-x|) :=
          mul_le_mul (Real.rpow_le_rpow hy h (sub_nonneg.mpr hr.le)) h5 hy h₄.le
        _ = _ := by ring
    exact he.trans (by linarith [mul_nonneg h₃.le h₂])

theorem power_transfer_integral (hx : ∀ ω, 0 ≤ X ω) (hy : ∀ ω, 0 ≤ Y ω)
    (mx : Measurable X) (my : Measurable Y) (hr : 1 < r) (hv : r < v) (hr' : r ≤ 2)
    (hR : 0 < R) :
    (∫⁻ ω, ‖Y ω‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (3/2) * (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) +
      ENNReal.ofReal (R^(r-v)) * (∫⁻ ω, ‖Y ω‖ₑ ^ v ∂P) +
      ENNReal.ofReal (6*R^(r-1)) * (∫⁻ ω, ‖Y ω - X ω‖ₑ ∂P) := by
  have ma : Measurable (fun ω => ENNReal.ofReal (3/2) * ‖X ω‖ₑ ^ r) :=
    measurable_const.mul (mx.eNorm.pow_const r)
  have mb : Measurable (fun ω => ENNReal.ofReal (R^(r-v)) * ‖Y ω‖ₑ ^ v) :=
    measurable_const.mul (my.eNorm.pow_const v)
  have mc : Measurable (fun ω => ‖Y ω - X ω‖ₑ) := (my.sub mx).eNorm
  have mab : Measurable (fun ω =>
      ENNReal.ofReal (3/2) * ‖X ω‖ₑ ^ r + ENNReal.ofReal (R^(r-v)) * ‖Y ω‖ₑ ^ v) := ma.add mb
  rw [← lintegral_const_mul _ (mx.eNorm.pow_const r),
    ← lintegral_const_mul _ (my.eNorm.pow_const v),← lintegral_const_mul _ mc,
    ← lintegral_add_left ma,← lintegral_add_left mab]
  refine lintegral_mono fun ω => ?_
  have h₁ := hx ω
  have h₂ := hy ω
  have hr₀ := zero_le_one.trans hr.le
  have hv₀ := hr₀.trans hv.le
  rw [Real.eNorm_eq_ofReal h₁,Real.eNorm_eq_ofReal h₂,Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg h₁ hr₀,ENNReal.ofReal_rpow_of_nonneg h₂ hr₀,
    ENNReal.ofReal_rpow_of_nonneg h₂ hv₀,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (power_transfer h₁ h₂ hr hv hr' hR)

theorem uniform_transfer (hD : 0 < D) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hr : 1 < r) (hv : r < v) (hr' : r ≤ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X Y : Ω → ℝ,
      (∀ ω, 0 ≤ X ω) → (∀ ω, 0 ≤ Y ω) → Measurable X → Measurable Y →
      (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (D/2) →
      (∫⁻ ω, ‖Y ω‖ₑ ^ v ∂P) ≤ ENNReal.ofReal M →
      (∫⁻ ω, ‖Y ω - X ω‖ₑ ∂P) ≤ ENNReal.ofReal (K*δ) →
      (∫⁻ ω, ‖Y ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal D := by
  have ht : Tendsto (fun R : ℝ => R^(r-v) * M) atTop (𝓝 0) := by
    simpa only [neg_sub,zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr hv)).mul_const M
  obtain ⟨R,hR,h₁⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < D/8)))).exists
  have ht' : Tendsto (fun δ : ℝ => 6*R^(r-1)*(K*δ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (h.const_mul K).const_mul (6*R^(r-1))
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h₂⟩ := (hpositive.and
    (ht'.eventually (gt_mem_nhds (by positivity : (0:ℝ) < D/8)))).exists
  change 0 < δ at hδ
  refine ⟨δ,hδ,fun X Y hx hy mx my hi hj hk =>
    (power_transfer_integral hx hy mx my hr hv hr' hR).trans
      ((add_le_add (add_le_add (mul_le_mul' le_rfl hi) (mul_le_mul' le_rfl hj))
        (mul_le_mul' le_rfl hk)).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem finite_continuation {a b δ : ℝ} (ha : a ≤ b) (hδ : 0 < δ)
    (F : ℝ → Prop) (h₀ : F a)
    (hs : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc x b, y-x ≤ δ → F x → F y) : F b := by
  have hi (k : ℕ) : ∀ y ∈ Set.Icc a b, y ≤ a + k*δ → F y := by
    induction k with
    | zero =>
      intro y hy he
      simp only [Nat.cast_zero,zero_mul,add_zero] at he
      rwa [he.antisymm hy.1]
    | succ k ih =>
      intro y hy he
      rw [Nat.cast_succ,add_mul,one_mul] at he
      let x := max a (y-δ)
      have hxy : x ≤ y := max_le hy.1 (by linarith)
      have hx : x ∈ Set.Icc a b := ⟨le_max_left _ _,hxy.trans hy.2⟩
      exact hs x hx y ⟨hxy,hy.2⟩ (by linarith [show y-δ ≤ x from le_max_right _ _])
        (ih x hx (max_le (le_add_of_nonneg_right (by positivity)) (by linarith)))
  obtain ⟨k,hk⟩ := exists_nat_ge ((b-a)/δ)
  exact hi k b ⟨ha,le_rfl⟩ (by linarith [(div_le_iff₀ hδ).mp hk])

end NonlinearEW.Ordered
