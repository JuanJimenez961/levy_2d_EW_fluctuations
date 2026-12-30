import NonlinearEW.PositiveTruncation

/-!
# The two power series of admissible configurations

The proof uses the nonnegative integrals themselves. The triangular
recursions are compared with the closed-form profiles, first from above
and then from below at every smaller parameter.
-/

open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive

theorem freePartial_le {z : ℝ} (hz : z ∈ Ioo 0 radius) (n : ℕ) :
    ∀ t ≥ 0, ∀ u ∈ Icc 0 t, freePartial z n t (Ici u) ≤ ENNReal.ofReal (tail z t u) := by
  refine free_upper hz (freePartial z) (fun t _ _ hu => freePartial_zero hz.1.le t hu.1) ?_ n
  intro k t _ u hu
  rw [freePartial_succ hz.1.le _ hu.1, freeStep_eq]
  exact add_le_add le_rfl (triangle_le_square k _)

theorem le_freePartial {z w : ℝ} (hw : w ∈ Ioo 0 radius) (hwz : w < z) :
    ∃ n, ∀ t ≥ 0, ∀ u ∈ Icc 0 t,
      ENNReal.ofReal (tail w t u) ≤ freePartial z n t (Ici u) := by
  have hz := (hw.1.trans hwz).le
  refine free_lower hw hwz (freePartial z) (fun t _ _ hu => freePartial_zero hz t hu.1) ?_
  intro n t _ u hu
  rw [two_mul, freePartial_succ hz _ hu.1, freeStep_eq]
  exact add_le_add le_rfl (rectangle_le_triangle n n _)

theorem fixedPartial_le {z : ℝ} (hz : z ∈ Ioo 0 radius) (n : ℕ) :
    ∀ t ≥ 0, fixedPartial z n t ≤ ENNReal.ofReal (U (tilt z t)) := by
  refine fixed_upper hz (fixedPartial z) (freePartial z) ?_
    (fun t _ => fixedPartial_zero z t) ?_ n
  · intro k t ht
    simpa using freePartial_le hz k t ht t (right_mem_Icc.mpr ht)
  · intro k t ht
    rw [fixedPartial_succ z ht, fixedStep_eq]
    exact add_le_add le_rfl (triangle_le_square k _)

theorem le_fixedPartial {z w : ℝ} (hw : w ∈ Ioo 0 radius) (hwz : w < z) :
    ∃ n, ∀ t ≥ 0,
      ENNReal.ofReal (w / z * U (tilt w t)) ≤ fixedPartial z n t := by
  have hz := hw.1.trans hwz
  refine fixed_lower hw ⟨div_pos hw.1 hz, (div_lt_one hz).mpr hwz⟩
    (fixedPartial z) (freePartial z) ?_ (fun t _ => fixedPartial_zero z t) ?_
  · obtain ⟨i, hi⟩ := le_freePartial hw hwz
    exact ⟨i, fun t ht => by simpa using hi t ht t (right_mem_Icc.mpr ht)⟩
  · intro n i t ht
    rw [fixedPartial_succ z ht, fixedStep_eq]
    exact add_le_add le_rfl (rectangle_le_triangle n i _)

theorem free_tsum {z t u : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) (hu : u ∈ Icc 0 t) :
    (∑' n, ENNReal.ofReal z ^ (n+1) * minima n t (Ici u)) = ENNReal.ofReal (tail z t u) := by
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  simp_rw [← freePartial_apply]
  refine le_antisymm (iSup_le fun n => freePartial_le hz n t ht u hu) ?_
  have hlim := ENNReal.tendsto_ofReal ((continuousAt_tail hz t u ht).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio z)))
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hz.1] with w hw
  obtain ⟨n, hn⟩ := le_freePartial ⟨hw.1, hw.2.trans hz.2⟩ hw.2
  exact le_iSup_of_le n (hn t ht u hu)

theorem fixed_tsum {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    (∑' n, ENNReal.ofReal z ^ n * fixed n t) = ENNReal.ofReal (U (tilt z t)) := by
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  change (⨆ n, fixedPartial z n t) = _
  refine le_antisymm (iSup_le fun n => fixedPartial_le hz n t ht) ?_
  have he : ContinuousAt (fun w => tilt w t) z := continuousAt_id.mul_const _
  have hc : ContinuousAt (fun w => U (tilt w t)) z := by
    apply ContinuousAt.comp' (f := fun w => tilt w t) (g := U) _ he
    exact (hasDerivAt_U (tilt_mem hz ht)).continuousAt
  have hi : Tendsto (fun w : ℝ => w) (𝓝[<] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := ENNReal.tendsto_ofReal
    ((hi.div_const z).mul (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio z))))
  rw [div_self hz.1.ne', one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hz.1] with w hw
  obtain ⟨n, hn⟩ := le_fixedPartial ⟨hw.1, hw.2.trans hz.2⟩ hw.2
  exact le_iSup_of_le n (hn t ht)

/-- The configurations with every nonempty subset cost nonnegative.
The empty subset has cost zero by definition. -/
def admissible (n : ℕ) (p : Path) :=
  ∀ s : Bits, picked (n+1) s = true → 0 ≤ cost (n+1) p s

theorem admissible_iff (n : ℕ) (p : Path) : admissible n p ↔ 0 ≤ best n p :=
  le_best_iff.symm

def freeSet (n : ℕ) := {z : ℝ × Path | admissible n (push (0,z.1) z.2)}

def fixedSet (n : ℕ) := {p : Path | admissible n (push (0,0) p)}

theorem freeSet_measurable (n : ℕ) : MeasurableSet (freeSet n) := by
  simp only [freeSet, admissible_iff]
  exact measurableSet_le measurable_const (by fun_prop)

theorem fixedSet_measurable (n : ℕ) : MeasurableSet (fixedSet n) := by
  simp only [fixedSet, admissible_iff]
  exact measurableSet_le measurable_const (by fun_prop)

theorem freeSet_measure (n : ℕ) :
    (marks.prod (gaps n 0)) (freeSet n) = minima n 0 (Ici 0) := by
  rw [minima, Measure.map_apply (by fun_prop) measurableSet_Ici]
  simp only [freeSet, admissible_iff]
  rfl

theorem fixedSet_measure (n : ℕ) : gaps n 0 (fixedSet n) = fixed n 0 := by
  rw [← lintegral_indicator_one (fixedSet_measurable _)]
  simp only [fixedSet, admissible_iff, Set.indicator, mem_ofPred, Pi.one_apply, fixed, hit]

theorem freeSet_finite (n : ℕ) : (marks.prod (gaps n 0)) (freeSet n) < ∞ := by
  obtain ⟨z, hz, hz'⟩ := exists_between radius_pos
  have h := free_tsum ⟨hz, hz'⟩ (le_refl 0) ⟨le_refl 0, le_refl 0⟩
  have h' := ne_top_of_tsum_ne_top (h.trans_ne ENNReal.ofReal_ne_top) n
  rw [freeSet_measure, lt_top_iff_ne_top]
  intro he
  apply h'
  rw [he, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')]

theorem fixedSet_finite (n : ℕ) : gaps n 0 (fixedSet n) < ∞ := by
  obtain ⟨z, hz, hz'⟩ := exists_between radius_pos
  have h := fixed_tsum ⟨hz, hz'⟩ (le_refl 0)
  have h' := ne_top_of_tsum_ne_top (h.trans_ne ENNReal.ofReal_ne_top) n
  rw [fixedSet_measure, lt_top_iff_ne_top]
  intro he
  apply h'
  rw [he, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hz).ne')]

/-- With `n+1` free vertices there are `n` internal gaps. -/
def d : ℕ → ℝ
  | 0 => 0
  | n+1 => ∫ p, (freeSet n).indicator 1 p ∂marks.prod (gaps n 0)

/-- With a left endpoint at zero there is one gap per free vertex. -/
def dFixed (n : ℕ) := ∫ p, (fixedSet n).indicator (1 : Path → ℝ) p ∂gaps n 0

@[simp] theorem d_zero : d 0 = 0 := rfl

theorem d_succ (n : ℕ) : d (n+1) = (minima n 0 (Ici 0)).toReal := by
  rw [d, integral_indicator_one (freeSet_measurable _), measureReal_def, freeSet_measure]

theorem dFixed_eq (n : ℕ) : dFixed n = (fixed n 0).toReal := by
  rw [dFixed, integral_indicator_one (fixedSet_measurable _), measureReal_def, fixedSet_measure]

@[simp] theorem dFixed_zero : dFixed 0 = 1 := by simp [dFixed_eq]

@[simp] theorem d_one : d 1 = 1 := by
  rw [d_succ 0, minima_zero _ (le_refl _)]
  simp

theorem d_nonneg (n : ℕ) : 0 ≤ d n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [d_succ]; exact ENNReal.toReal_nonneg

theorem dFixed_nonneg (n : ℕ) : 0 ≤ dFixed n := by
  rw [dFixed_eq]; exact ENNReal.toReal_nonneg

private theorem toReal_sum {f : ℕ → ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) (h : ∑' n, f n = ENNReal.ofReal c) :
    HasSum (fun n => (f n).toReal) c := by
  have hn := h.trans_ne ENNReal.ofReal_ne_top
  have hs := ENNReal.summable_toReal hn
  rw [hs.hasSum_iff, ← ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun _ => ENNReal.toReal_nonneg)) hc,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs]
  simp only [fun n => ENNReal.ofReal_toReal (ne_top_of_tsum_ne_top hn n), h]

theorem free_series {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    HasSum (fun n : ℕ => d n * z ^ n) (A z * exp (A z)) := by
  have h := free_tsum hz (le_refl 0) ⟨le_refl 0, le_refl 0⟩
  rw [tail_diag, tilt_zero] at h
  rw [← hasSum_nat_add_iff' 1]
  simpa only [d_succ, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.1.le,
    Finset.sum_range_one, d_zero, zero_mul, mul_zero, sub_zero, C, mul_comm] using
    toReal_sum (C_pos hz).le h

theorem fixed_series {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    HasSum (fun n : ℕ => dFixed n * z ^ n) (exp (A z)) := by
  have h := fixed_tsum hz (le_refl 0)
  rw [tilt_zero] at h
  simpa only [dFixed_eq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.1.le,
    U, mul_comm] using toReal_sum (U_pos z).le h

end NonlinearEW.Positive
