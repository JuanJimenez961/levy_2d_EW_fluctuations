import NonlinearEW.PositiveCollision

/-!
# Comparison of finite truncations with the explicit solution

A strictly smaller parameter leaves a positive gap in the one-vertex term.
This allows a comparison to move backwards across a whole compact interval
in finitely many steps. This argument replaces analytic continuation and
works directly for nonnegative integrals, before any finiteness is known.
-/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
namespace NonlinearEW.Positive

/-- Transfer a lower bound backwards by uniform continuity. -/
theorem propagate (f : ℝ → ℝ → ℝ) (B : ℕ → ℝ → ℝ → ℝ≥0∞) {T ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε)
    (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ univ))
    (h₀ : ∀ t ≥ T, ∀ u ∈ Icc 0 t, ENNReal.ofReal (f t u) ≤ B 0 t u)
    (hs : ∀ n r, r ∈ Icc 0 T →
        (∀ t ≥ r, ∀ u ∈ Icc 0 t, ENNReal.ofReal (f t u) ≤ B n t u) →
        ∃ k, ∀ t ≥ 0, ∀ u ∈ Icc 0 t, ENNReal.ofReal (f (max t r) u) +
          (if t < r then ENNReal.ofReal ε else 0) ≤ B k t u) :
    ∃ k, ∀ t ≥ 0, ∀ u ∈ Icc 0 t, ENNReal.ofReal (f t u) ≤ B k t u := by
  have hsub : Icc 0 T ×ˢ Icc 0 T ⊆ Ici 0 ×ˢ (univ : Set ℝ) :=
    fun _ hx => ⟨hx.1.1, mem_univ _⟩
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hc.mono hsub)) ε hε
  have hiter (m : ℕ) : ∃ k, ∀ t ≥ max 0 (T - m * (d / 2)), ∀ u ∈ Icc 0 t,
      ENNReal.ofReal (f t u) ≤ B k t u := by
    induction m with
    | zero => exact ⟨0, by simpa [max_eq_right hT] using h₀⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      let r := max 0 (T - m * (d / 2))
      have hr : r ∈ Icc 0 T := ⟨le_max_left _ _,
        max_le hT (sub_le_self _ (by positivity))⟩
      obtain ⟨k, hk⟩ := hs n r hr hn
      refine ⟨k, fun t ht u hu => ?_⟩
      have ht₀ := (le_max_left _ _).trans ht
      apply LE.le.trans _ (hk t ht₀ u hu)
      by_cases h : t < r
      · rw [ite_eq_left h, max_eq_right h.le]
        have h' : T - ((m : ℝ) + 1) * (d / 2) ≤ t := by
          simpa only [Nat.cast_succ] using (le_max_right _ _).trans ht
        have hd' : dist (t,u) (r,u) < d := by
          have e : r = T - m * (d / 2) :=
            max_eq_right (le_of_lt (lt_of_le_of_lt ht₀ ((lt_sup_iff.mp h).resolve_left ht₀.not_gt)))
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_lt_iff]
          exact ⟨abs_lt.mpr (by constructor <;> dsimp <;> rw [e] at h ⊢ <;> linarith), hd⟩
        have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans (h.le.trans hr.2)⟩
        have hc' := hclose (t,u) ⟨⟨ht₀, h.le.trans hr.2⟩, hu'⟩ (r,u) ⟨hr, hu'⟩ hd'
        rw [Real.dist_eq] at hc'
        exact (ENNReal.ofReal_le_ofReal
          (by have h'' : f t u - f r u < ε := (abs_lt.mp hc').2; linarith)).trans
          ENNReal.ofReal_add_le
      · rw [ite_eq_right h, max_eq_left (not_lt.mp h), add_zero]
  obtain ⟨m, hm⟩ := exists_nat_gt (T / (d / 2))
  have he := (div_lt_iff₀ (half_pos hd)).mp hm
  simpa [max_eq_left (sub_nonpos.mpr he.le)] using hiter m

def freeStep (z : ℝ) (m : ℝ → Measure ℝ) (t u : ℝ) :=
  ENNReal.ofReal (z * exp (-u)) + ∫⁻ b in Ici t, cross b u (m b) (m b)

theorem free_upper {z : ℝ} (hz : z ∈ Ioo 0 radius) (m : ℕ → ℝ → Measure ℝ)
    [∀ n b, SFinite (m n b)]
    (h₀ : ∀ t ≥ 0, ∀ u ∈ Icc 0 t, m 0 t (Ici u) = ENNReal.ofReal (z * exp (-u)))
    (hs : ∀ n t, 0 ≤ t → ∀ u ∈ Icc 0 t, m (n+1) t (Ici u) ≤ freeStep z (m n) t u)
    (n : ℕ) : ∀ t ≥ 0, ∀ u ∈ Icc 0 t, m n t (Ici u) ≤ ENNReal.ofReal (tail z t u) := by
  induction n with
  | zero =>
    intro t ht u hu
    rw [h₀ t ht u hu, tail_recursion hz ht hu.2]
    exact le_add_right le_rfl
  | succ n ih =>
    intro t ht u hu
    apply (hs n t ht u hu).trans
    rw [tail_recursion hz ht hu.2, freeStep]
    refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Ici ?_)
    intro b hb
    have hb' : 0 ≤ b := ht.trans hb
    have hu' : u ∈ Icc 0 b := ⟨hu.1, hu.2.trans hb⟩
    have hcmp : ∀ x ∈ Icc 0 b,
        m n b (Ici x) ≤ cap b (C (tilt z b)) (U (tilt z b)) (Ici x) := by
      intro x hx
      rw [cap_tail hx.2 (C_pos (tilt_mem hz hb')).le (U_pos _).le]
      exact ih b hb' x hx
    rw [← candidate_cross hz hb' hu'.2]
    exact cross_mono hu' hcmp hcmp

theorem free_lower {z w : ℝ} (hw : w ∈ Ioo 0 radius) (hwz : w < z)
    (m : ℕ → ℝ → Measure ℝ) [∀ n b, SFinite (m n b)]
    (h₀ : ∀ t ≥ 0, ∀ u ∈ Icc 0 t, m 0 t (Ici u) = ENNReal.ofReal (z * exp (-u)))
    (hs : ∀ n t, 0 ≤ t → ∀ u ∈ Icc 0 t, freeStep z (m n) t u ≤ m (2*n+1) t (Ici u)) :
    ∃ n, ∀ t ≥ 0, ∀ u ∈ Icc 0 t, ENNReal.ofReal (tail w t u) ≤ m n t (Ici u) := by
  have hlim : Tendsto (fun t => tail w t 0) atTop (𝓝 w) := by simpa using tendsto_tail hw 0
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hwz))
  let a := max 0 T
  have ha : 0 ≤ a := le_max_left _ _
  refine propagate (tail w) (fun n t u => m n t (Ici u)) ha
    (mul_pos (sub_pos.mpr hwz) (exp_pos (-a))) (continuousOn_tail hw) ?_ ?_
  · intro t ht u hu
    rw [h₀ t (ha.trans ht) u hu]
    exact ENNReal.ofReal_le_ofReal ((tail_le hw (ha.trans ht) hu.1).trans
      (mul_le_mul_of_nonneg_right (le_of_lt (hT t ((le_max_right _ _).trans ht)))
        (exp_pos _).le))
  · intro n r hr ih
    refine ⟨2*n+1, fun t ht u hu => ?_⟩
    apply LE.le.trans _ (hs n t ht u hu)
    have hf : 0 ≤ max t r := ht.trans (le_max_left _ _)
    rw [tail_recursion hw hf (hu.2.trans (le_max_left _ _)), freeStep, add_right_comm]
    apply add_le_add
    · by_cases h : t < r
      · rw [ite_eq_left h, ← ENNReal.ofReal_add (mul_pos hw.1 (exp_pos _)).le
          (mul_pos (sub_pos.mpr hwz) (exp_pos _)).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have he := exp_le_exp.mpr (neg_le_neg (hu.2.trans (h.le.trans hr.2)))
        nlinarith [mul_le_mul_of_nonneg_left he (sub_pos.mpr hwz).le]
      · rw [ite_eq_right h, add_zero]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hwz.le (exp_pos _).le)
    · apply LE.le.trans _ (lintegral_mono_set (Ici_subset_Ici.mpr (le_max_left t r)))
      refine setLIntegral_mono' measurableSet_Ici ?_
      intro b hb
      have hb' : 0 ≤ b := hf.trans hb
      have hu' : u ∈ Icc 0 b := ⟨hu.1, hu.2.trans ((le_max_left _ _).trans hb)⟩
      have hcmp : ∀ x ∈ Icc 0 b,
          cap b (C (tilt w b)) (U (tilt w b)) (Ici x) ≤ m n b (Ici x) := by
        intro x hx
        rw [cap_tail hx.2 (C_pos (tilt_mem hw hb')).le (U_pos _).le]
        exact ih b ((le_max_right _ _).trans hb) x hx
      rw [← candidate_cross hw hb' hu'.2]
      exact cross_mono hu' hcmp hcmp


def fixedStep (B : ℝ → ℝ≥0∞) (m : ℝ → Measure ℝ) (t : ℝ) :=
  1 + ∫⁻ b in Ici t, B b * m b (Ici b)

theorem fixed_upper {z : ℝ} (hz : z ∈ Ioo 0 radius) (B : ℕ → ℝ → ℝ≥0∞)
    (m : ℕ → ℝ → Measure ℝ) (hm : ∀ n t, 0 ≤ t → m n t (Ici t) ≤ ENNReal.ofReal (C (tilt z t)))
    (h₀ : ∀ t ≥ 0, B 0 t = 1)
    (hs : ∀ n t, 0 ≤ t → B (n+1) t ≤ fixedStep (B n) (m n) t)
    (n : ℕ) : ∀ t ≥ 0, B n t ≤ ENNReal.ofReal (U (tilt z t)) := by
  induction n with
  | zero =>
    intro t ht
    rw [h₀ t ht, U_recursion hz ht]
    exact le_add_right le_rfl
  | succ n ih =>
    intro t ht
    apply (hs n t ht).trans
    rw [U_recursion hz ht, fixedStep]
    refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Ici ?_)
    intro b hb
    have hb' : 0 ≤ b := ht.trans hb
    rw [ENNReal.ofReal_mul (U_pos _).le]
    exact mul_le_mul' (ih b hb') (hm n b hb')

theorem fixed_lower {w a : ℝ} (hw : w ∈ Ioo 0 radius) (ha : a ∈ Ioo 0 1)
    (B : ℕ → ℝ → ℝ≥0∞) (m : ℕ → ℝ → Measure ℝ)
    (hm : ∃ i, ∀ t ≥ 0, ENNReal.ofReal (C (tilt w t)) ≤ m i t (Ici t))
    (h₀ : ∀ t ≥ 0, B 0 t = 1)
    (hs : ∀ n i t, 0 ≤ t → fixedStep (B n) (m i) t ≤ B (n+i+1) t) :
    ∃ n, ∀ t ≥ 0, ENNReal.ofReal (a * U (tilt w t)) ≤ B n t := by
  obtain ⟨i, hi⟩ := hm
  have htend := (tendsto_U_zero.comp (tendsto_tilt hw)).const_mul a
  rw [mul_one] at htend
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds ha.2))
  have hc : ContinuousOn (fun p : ℝ × ℝ => a * U (tilt w p.1)) (Ici 0 ×ˢ univ) :=
    fun p hp => (continuousAt_const.mul
      ((hasDerivAt_U_tilt hw hp.1).continuousAt.comp continuousAt_fst)).continuousWithinAt
  suffices ∃ n, ∀ t ≥ 0, ∀ _u ∈ Icc 0 t, ENNReal.ofReal (a * U (tilt w t)) ≤ B n t by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, fun t ht => hn t ht 0 (left_mem_Icc.mpr ht)⟩
  refine propagate (fun t _ => a * U (tilt w t)) (fun n t _ => B n t)
    (le_max_left (0:ℝ) T) (sub_pos.mpr ha.2) hc ?_ ?_
  · intro t ht _ _
    rw [h₀ t ((le_max_left _ _).trans ht), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (hT t ((le_max_right _ _).trans ht)))
  · intro n r hr ih
    refine ⟨n+i+1, fun t ht u hu => ?_⟩
    apply LE.le.trans _ (hs n i t ht)
    have hf : 0 ≤ max t r := ht.trans (le_max_left _ _)
    rw [ENNReal.ofReal_mul ha.1.le, U_recursion hw hf, mul_add, mul_one,
      fixedStep, add_right_comm]
    apply add_le_add
    · have he : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
        rw [← ENNReal.ofReal_add ha.1.le (sub_nonneg.mpr ha.2.le), add_sub_cancel, ENNReal.ofReal_one]
      apply LE.le.trans _ he.le
      exact add_le_add le_rfl (by split <;> simp)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply LE.le.trans _ (lintegral_mono_set (Ici_subset_Ici.mpr (le_max_left t r)))
      refine setLIntegral_mono' measurableSet_Ici ?_
      intro b hb
      have hb' : 0 ≤ b := hf.trans hb
      have h := ih b ((le_max_right _ _).trans hb) 0 (left_mem_Icc.mpr hb')
      rw [ENNReal.ofReal_mul (U_pos _).le, ← mul_assoc, ← ENNReal.ofReal_mul ha.1.le]
      exact mul_le_mul' h (hi b hb')

end NonlinearEW.Positive
