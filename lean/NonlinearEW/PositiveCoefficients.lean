import NonlinearEW.PositiveSeries

/-! # Positivity and the first coefficients -/
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive

theorem cross_lower {b u : ℝ} (hu : u ≤ b) (m n : Measure ℝ) :
    m (Ici b) * n (Ici b) ≤ cross b u m n := by
  rw [mul_comm, ← setLIntegral_const, cross]
  refine LE.le.trans (setLIntegral_mono' measurableSet_Ici ?_) (lintegral_mono_set (subset_univ _))
    |>.trans (by rw [Measure.restrict_univ])
  intro v hv
  simp only [hit_cross, ite_eq_left (hu.trans hv)]
  exact measure_mono (Ici_subset_Ici.mpr (max_le hu (by linarith [show b ≤ v from hv])))

private theorem positive_ray {t : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ b ≥ t, 0 < f b) : 0 < ∫⁻ b in Ici t, f b := by
  rw [lintegral_pos_iff_support hf]
  have hsub : Ici t ⊆ Function.support f := fun b hb => (h b hb).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.restrict_apply measurableSet_Ici, inter_self, Real.volume_Ici]
  exact ENNReal.zero_lt_top

theorem minima_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < minima n t (Ici t) := by
  induction n generalizing t with
  | zero => rw [minima_zero _ ht]; exact ENNReal.ofReal_pos.mpr (exp_pos _)
  | succ n ih =>
    rw [free_recursion]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    rw [Nat.sub_zero]
    apply positive_ray (measurable_cross_minima 0 n t)
    intro b hb
    apply lt_of_lt_of_le _ (cross_lower hb _ _)
    rw [minima_zero _ (ht.trans hb)]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' (ih (ht.trans hb)).ne'

theorem fixed_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < fixed n t := by
  cases n with
  | zero => simp
  | succ n =>
    rw [fixed_recursion n ht]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    simp only [Nat.sub_zero, fixed_zero, one_mul]
    exact positive_ray (measurable_diag n) (fun _ hb => minima_pos n (ht.trans hb))

theorem d_pos (n : ℕ) : 0 < d (n+1) := by
  rw [d_succ, ENNReal.toReal_pos_iff, ← freeSet_measure]
  exact ⟨by rw [freeSet_measure]; exact minima_pos _ le_rfl, freeSet_finite _⟩

theorem dFixed_pos (n : ℕ) : 0 < dFixed n := by
  rw [dFixed_eq, ENNReal.toReal_pos_iff, ← fixedSet_measure]
  exact ⟨by rw [fixedSet_measure]; exact fixed_pos _ le_rfl, fixedSet_finite _⟩

private theorem cross_single {b : ℝ} (hb : 0 ≤ b) :
    cross b 0 (minima 0 b) (minima 0 b) = ENNReal.ofReal (exp (-b) * (1+b)) := by
  have he (u : ℝ) (hu : u ∈ Icc 0 b) :
      minima 0 b (Ici u) = cap b (exp (-b)) 1 (Ici u) := by
    rw [cap_tail hu.2 (exp_pos _).le zero_le_one, minima_zero b hu.1, one_mul, ← exp_add]
    ring_nf
  have h : cross b 0 (minima 0 b) (minima 0 b) =
      cross b 0 (cap b (exp (-b)) 1) (cap b (exp (-b)) 1) := by
    have hu := left_mem_Icc.mpr hb
    exact le_antisymm
      (cross_mono hu (fun x hx => (he x hx).le) (fun x hx => (he x hx).le))
      (cross_mono hu (fun x hx => (he x hx).ge) (fun x hx => (he x hx).ge))
  rw [h, cap_cross hb (exp_pos _).le zero_le_one, sub_zero, one_mul, sq, mul_assoc (exp (-b)) (exp (-b)) (exp b),
    ← exp_add, neg_add_cancel, exp_zero, mul_one]

@[simp] theorem d_two : d 2 = 2 := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun s => exp (-s) * (s+2))
      (-(exp (-x) * (1+x))) x := by
    intro x _
    convert! (hasDerivAt_id' x).neg.exp.mul ((hasDerivAt_id' x).add_const 2) using 1
    simp only [Pi.neg_apply]
    ring
  have ht : Tendsto (fun s : ℝ => exp (-s) * (s+2)) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
    simpa only [pow_one, zero_add, mul_zero, zero_mul, mul_comm, add_mul, mul_add] using h
  have hi := integrate_decreasing hd (fun x (hx : 0 < x) => by positivity) ht le_rfl
  simp only [neg_zero, exp_zero, one_mul, zero_add, ENNReal.ofReal_zero] at hi
  rw [d_succ 1, free_recursion 0]
  simp
  have he := setLIntegral_congr_fun (μ := volume) (measurableSet_Ici (a := (0:ℝ)))
    (f := fun b => cross b 0 (minima 0 b) (minima 0 b))
    (g := fun b => ENNReal.ofReal (exp (-b) * (1+b))) fun _ hb => cross_single hb
  rw [he, ← hi, ENNReal.toReal_ofReal (by norm_num)]

end NonlinearEW.Positive
