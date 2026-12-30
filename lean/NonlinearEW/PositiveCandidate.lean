import NonlinearEW.PositiveConstants

/-!
# The candidate solution of the minimum-gap recursion

For a lower bound `t` on the gaps, let `u ≤ t` be the required lower bound on
every nonempty subset cost. The proposed tail is an exponential in `t-u`.
Its integral equation will be compared to finite sums of actual configurations.
-/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
namespace NonlinearEW.Positive

def tilt (z t : ℝ) := z * exp (-t)

def tail (z t u : ℝ) := C (tilt z t) * exp (U (tilt z t) * (t - u))

def collision (z t u : ℝ) :=
  C (tilt z t) ^ 2 * exp (U (tilt z t) * (t - u)) * (1 + U (tilt z t) * (t - u))

@[simp] theorem tilt_zero (z : ℝ) : tilt z 0 = z := by simp [tilt]
@[simp] theorem tail_diag (z t : ℝ) : tail z t t = C (tilt z t) := by simp [tail]

theorem tilt_mem {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    tilt z t ∈ Ioo 0 radius :=
  ⟨mul_pos hz.1 (exp_pos _), lt_of_le_of_lt
    (mul_le_of_le_one_right hz.1.le (exp_le_one_iff.mpr (neg_nonpos.mpr ht))) hz.2⟩

theorem tail_pos {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) (u : ℝ) :
    0 < tail z t u := mul_pos (C_pos (tilt_mem hz ht)) (exp_pos _)

theorem collision_nonneg {z t u : ℝ} (_hz : z ∈ Ioo 0 radius) (_ht : 0 ≤ t) (hu : u ≤ t) :
    0 ≤ collision z t u := by
  have h := U_pos (tilt z t)
  have hn := sub_nonneg.mpr hu
  unfold collision
  positivity

theorem tail_le {z t u : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    tail z t u ≤ tail z t 0 * exp (-u) := by
  rw [tail, tail, mul_assoc, ← exp_add, sub_zero]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (C_pos (tilt_mem hz ht)).le
  nlinarith [one_lt_U (tilt_mem hz ht)]

theorem tendsto_tilt {z : ℝ} (hz : z ∈ Ioo 0 radius) : Tendsto (tilt z) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ =>
    (mul_pos hz.1 (exp_pos _))⟩
  simpa using! tendsto_exp_neg_atTop_nhds_zero.const_mul z

theorem tendsto_tail {z : ℝ} (hz : z ∈ Ioo 0 radius) (u : ℝ) :
    Tendsto (fun t => tail z t u) atTop (𝓝 (z * exp (-u))) := by
  have hu : Tendsto (fun t => U (tilt z t)) atTop (𝓝 1) := tendsto_U_zero.comp (tendsto_tilt hz)
  have h₁ : Tendsto (fun t => (U (tilt z t) - 1) * t) atTop (𝓝 0) := by
    have hb := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul z).mul (hu.pow 2)
    rw [mul_zero, zero_mul] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mul_nonneg (sub_nonneg.mpr (one_lt_U (tilt_mem hz ht)).le) ht
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have h := tilt_mem hz ht
      refine (mul_le_mul_of_nonneg_right ((U_sub_one_le_C h).trans (C_le_mul_U_sq h)) ht).trans ?_
      rw [pow_one]
      unfold tilt
      exact le_of_eq (by ring)
  have h₂ := (tendsto_density_zero.comp (tendsto_tilt hz)).mul_const z
  have h := h₂.mul (h₁.sub (hu.mul_const u)).rexp
  rw [one_mul, one_mul, zero_sub] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change density (tilt z t) * z * exp ((U (tilt z t) - 1) * t - U (tilt z t) * u) = tail z t u
  rw [tail, ← density_mul]
  have he : (U (tilt z t) - 1) * t - U (tilt z t) * u =
      -t + U (tilt z t) * (t - u) := by ring
  rw [he, exp_add]
  unfold tilt
  ring

theorem hasDerivAt_tilt (z t : ℝ) : HasDerivAt (tilt z) (-(tilt z t)) t := by
  simpa [tilt] using! ((hasDerivAt_id' t).neg.exp.const_mul z)

theorem hasDerivAt_A_tilt {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    HasDerivAt (fun s => A (tilt z s)) (-(C (tilt z t))) t := by
  have h := tilt_mem hz ht
  convert! (hasDerivAt_A h).comp t (hasDerivAt_tilt z t) using 1
  rw [mul_neg, div_mul_cancel₀ _ h.1.ne']

theorem hasDerivAt_U_tilt {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    HasDerivAt (fun s => U (tilt z s)) (-(U (tilt z t) * C (tilt z t))) t := by
  simpa [U] using! (hasDerivAt_A_tilt hz ht).exp

theorem hasDerivAt_C_tilt {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    HasDerivAt (fun s => C (tilt z s))
      (-(C (tilt z t) ^ 2 + C (tilt z t) * U (tilt z t))) t := by
  have h := tilt_mem hz ht
  convert! (hasDerivAt_C h).comp t (hasDerivAt_tilt z t) using 1
  rw [mul_neg, div_mul_cancel₀ _ h.1.ne']

theorem hasDerivAt_tail {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => tail z s u) (-(collision z t u)) t := by
  convert! (hasDerivAt_C_tilt hz ht).mul
    ((hasDerivAt_U_tilt hz ht).mul ((hasDerivAt_id' t).sub_const u)).exp using 1
  simp only [collision, Pi.mul_apply]
  ring

theorem continuousAt_tail {z : ℝ} (hz : z ∈ Ioo 0 radius) (t u : ℝ) (ht : 0 ≤ t) :
    ContinuousAt (fun w => tail w t u) z := by
  have h := tilt_mem hz ht
  have he : ContinuousAt (fun w => tilt w t) z := continuousAt_id.mul continuousAt_const
  have hc : ContinuousAt (fun w => C (tilt w t)) z := by
    apply ContinuousAt.comp' (f := fun w => tilt w t) (g := C) _ he
    exact (hasDerivAt_C h).continuousAt
  have hu : ContinuousAt (fun w => U (tilt w t)) z := by
    apply ContinuousAt.comp' (f := fun w => tilt w t) (g := U) _ he
    exact (hasDerivAt_U h).continuousAt
  exact hc.mul (hu.mul_const (t - u)).rexp

theorem continuousOn_tail {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    ContinuousOn (fun p : ℝ × ℝ => tail z p.1 p.2) (Ici 0 ×ˢ univ) := by
  intro p hp
  exact (((hasDerivAt_C_tilt hz hp.1).continuousAt.comp continuousAt_fst).mul
    (((hasDerivAt_U_tilt hz hp.1).continuousAt.comp continuousAt_fst).mul
      (continuousAt_fst.sub continuousAt_snd)).rexp).continuousWithinAt

theorem integrate_decreasing {f g : ℝ → ℝ} {a l : ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt f (-(g x)) x)
    (hn : ∀ x ∈ Ioi a, 0 ≤ g x) (ht : Tendsto f atTop (𝓝 l)) (hl : 0 ≤ l) :
    ENNReal.ofReal (f a) = ENNReal.ofReal l + ∫⁻ x in Ici a, ENNReal.ofReal (g x) := by
  have hd' : ∀ x ∈ Ici a, HasDerivAt (-f) (g x) x := fun x hx =>
    by simpa using (hd x hx).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd' hn ht.neg
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd' hn ht.neg
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi a)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn x hx
  have h := integral_nonneg_of_ae hn'
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal hi hn',
    ← ENNReal.ofReal_add hl h, he, Pi.neg_apply]
  congr 1
  ring

theorem tail_recursion {z t u : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) (hu : u ≤ t) :
    ENNReal.ofReal (tail z t u) = ENNReal.ofReal (z * exp (-u)) +
      ∫⁻ b in Ici t, ENNReal.ofReal (collision z b u) :=
  integrate_decreasing (fun _ hx => hasDerivAt_tail hz (ht.trans hx) u)
    (fun _ hx => collision_nonneg hz (ht.trans (le_of_lt hx)) (hu.trans (le_of_lt hx)))
    (tendsto_tail hz u) (mul_pos hz.1 (exp_pos _)).le

theorem U_recursion {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    ENNReal.ofReal (U (tilt z t)) = 1 +
      ∫⁻ b in Ici t, ENNReal.ofReal (U (tilt z b) * C (tilt z b)) := by
  rw [← ENNReal.ofReal_one]
  exact integrate_decreasing (fun _ hx => hasDerivAt_U_tilt hz (ht.trans hx))
    (fun _ hx => (mul_pos (U_pos _) (C_pos (tilt_mem hz (ht.trans (le_of_lt hx))))).le)
    (tendsto_U_zero.comp (tendsto_tilt hz)) zero_le_one

theorem integral_C_tilt {z t : ℝ} (hz : z ∈ Ioo 0 radius) (ht : 0 ≤ t) :
    (∫ s in Ioi t, C (tilt z s)) = A (tilt z t) := by
  have hd : ∀ x ∈ Ici t, HasDerivAt (fun s => -A (tilt z s)) (C (tilt z x)) x :=
    fun x hx => by simpa using! (hasDerivAt_A_tilt hz (ht.trans hx)).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun _ hx => (C_pos (tilt_mem hz (ht.trans (le_of_lt hx)))).le)
    (tendsto_A_zero.comp (tendsto_tilt hz)).neg
  simpa using h

end NonlinearEW.Positive
