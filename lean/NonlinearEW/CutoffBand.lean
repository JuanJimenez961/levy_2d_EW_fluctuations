import NonlinearEW.CutoffVolterra

/-!
# A single measurable limit for every upper cutoff

The geometric levels only select the representative. Their summable error
ensures almost sure convergence at each deterministic point. Fatou's lemma
then gives the same error bound for every positive lower cutoff.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff

/-- Geometric levels avoid any dependence on the exponent chosen for the proof. -/
def level (L : ℝ) (n : ℕ) := L * (1/2:ℝ)^n

lemma level_pos (hL : 0 < L) (n : ℕ) : 0 < level L n := by
  unfold level
  positivity

lemma level_le (hL : 0 ≤ L) (n : ℕ) : level L n ≤ L :=
  mul_le_of_le_one_right hL (pow_le_one₀ (by norm_num) (by norm_num))

lemma level_anti (hL : 0 ≤ L) : Antitone (level L) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hL

lemma level_zero (L : ℝ) : Tendsto (level L) atTop (𝓝 0) := by
  unfold level
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul L

omit [IsProbabilityMeasure P] in
/-- A bound by a positive power of the coarser cutoff gives a summable
Cauchy modulus on the geometric sequence. -/
theorem ae_geometric {F : ℝ → Ω → ℝ} {δ C : ℝ} (hL : 0 < L)
    (hp : 1 ≤ ENNReal.ofReal p) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hm : ∀ b, Measurable (F b))
    (he : ∀ a b, 0 < a → a ≤ b → b ≤ L →
      eLpNorm (F a - F b) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * b^δ)) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n => F (level L n) ω) atTop (𝓝 l) := by
  let r := (1/2:ℝ)^δ
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : ENNReal.ofReal r < 1 := ENNReal.ofReal_lt_one.mpr <|
    Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  let B := fun k : ℕ => ENNReal.ofReal (C*L^δ + 1) * (ENNReal.ofReal r)^k
  have hsum : ∑' k, B k ≠ ∞ := by
    unfold B
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr1).ne')
  have hmod (k n j : ℕ) (hk : k ≤ j) (hj : j ≤ n) :
      eLpNorm (F (level L n) - F (level L j)) (ENNReal.ofReal p) P < B k := by
    refine (he _ _ (level_pos hL n) (level_anti hL.le hj) (level_le hL.le j)).trans_lt ?_
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (level_pos hL j).le (level_anti hL.le hk) hδ.le) hC)).trans_lt ?_
    have ht : (level L k)^δ = L^δ * r^k := by
      unfold level r
      rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (k:ℝ), Real.rpow_mul_natCast (by norm_num)]
    unfold B
    rw [ht, ← mul_assoc, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos hr _)
  apply Lp.ae_tendsto_of_cauchy_eLpNorm
    (fun n => (hm (level L n)).aestronglyMeasurable) hp hsum
  intro k n j hn hj
  rcases le_total j n with h|h
  · exact hmod k n j hj h
  · rw [eLpNorm_sub_comm]
    exact hmod k j n hn h

/-- Bound on the Lᵖ norm of any field up to time T. -/
def bound (m : Profile) (α β L p T : ℝ) :=
  (m.size^p * (2 * Real.exp (rate α β L p * T)))^(1/p)

lemma bound_nonneg (m : Profile) : 0 ≤ bound m α β L p T :=
  Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg m.nn _) (by positivity)) _

lemma bound_mono (m : Profile) (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hp : α < p) (hp2 : p < 2) {s : ℝ} (ht : s ≤ T) :
    bound m α β L p s ≤ bound m α β L p T := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg m.nn _) (by positivity)) ?_
    (one_div_pos.mpr hp0).le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (rate_pos hα hβ hL hp hp2).le))
      (by norm_num)) (Real.rpow_nonneg m.nn _)

omit [IsProbabilityMeasure P] in
/-- The p-th root recovers the power `(p-α)/p` of the cutoff. -/
private lemma root_bound {F : Ω → ℝ} (m : Profile) (hf : Measurable F)
    (hp : 0 < p) (hb : 0 ≤ b) (q : SpaceTime 2)
    (he : (∫⁻ ω, ‖F ω‖ₑ^p ∂P) ≤ ENNReal.ofReal (m.size^p * b^(p-α)) * envelope α β L p q) :
    eLpNorm F (ENNReal.ofReal p) P ≤ ENNReal.ofReal (bound m α β L p q.1 * b^((p-α)/p)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine (ENNReal.rpow_le_rpow he (one_div_pos.mpr hp).le).trans_eq ?_
  have hM := Real.rpow_nonneg m.nn p
  have hD := Real.rpow_nonneg hb (p-α)
  unfold envelope bound
  rw [← ENNReal.ofReal_mul (mul_nonneg hM hD), mul_right_comm (m.size^p),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp).le,
      Real.mul_rpow (by positivity) hD, ← Real.rpow_mul hb, ← mul_div_assoc, mul_one]

end Cutoff

namespace Profile
open Cutoff
variable (m : Profile)

/-- Real-valued finite-band series, with both endpoints explicit. -/
def bandAt (N : Kernel Ω (Atom (Space 2))) (α β b L : ℝ) (q : SpaceTime 2) (ω : Ω) : ℝ :=
  (sol heat (weight β b L) 0 m.val (mass α β b L) (N ω) q).toReal

theorem bandAt_meas : Measurable fun u : SpaceTime 2 × Ω => m.bandAt N α β b L u.1 u.2 :=
  (measurable_sol_kernel heat _ 0 _ measurable_heat (measurable_weight _ _ _)
    m.heatFlow.measurable _ N).ennreal_toReal

theorem bandAt_at (q : SpaceTime 2) : Measurable (m.bandAt N α β b L q) := by
  have h := (m.bandAt_meas (N:=N) (α:=α) (β:=β) (b:=b) (L:=L)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  exact h

omit [IsSFiniteKernel N] in
theorem bandAt_cutHeight (N : Kernel Ω (Atom (Space 2))) (α β b : ℝ) (q : SpaceTime 2) (ω : Ω) :
    m.bandAt N α β b (cutHeight β) q ω = (m.band α β b (N ω) q).toReal := rfl

theorem bandAt_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    eLpNorm (m.bandAt N α β b L q) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cutoff.bound m α β L p q.1) := by
  have h := moment_bound m hN hα hβ hb hbL hp hp2 q hq
  have he : (∫⁻ ω, ‖m.bandAt N α β b L q ω‖ₑ^p ∂P) ≤
      ENNReal.ofReal (m.size^p * (1:ℝ)^(p-α)) * envelope α β L p q := by
    rw [Real.one_rpow, mul_one]
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [ae_finitize_eq hN] with ω hw
    simp only [field,profileVersion,hw,bandAt,le_refl]
  simpa only [Real.one_rpow,mul_one] using
    root_bound m (m.bandAt_at q) (zero_lt_one.trans (hα.trans hp)) zero_le_one q he

theorem bandAt_cauchy (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    eLpNorm (m.bandAt N α β a L q - m.bandAt N α β b L q) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cutoff.bound m α β L p q.1 * b^((p-α)/p)) := by
  refine root_bound m ((m.bandAt_at q).sub (m.bandAt_at q)) (zero_lt_one.trans (hα.trans hp))
    (ha.le.trans hab) q ?_
  refine le_trans (lintegral_mono_ae ?_) (Cutoff.cauchy m hN hα hβ ha hab hb hp hp2 q hq)
  filter_upwards [ae_finitize_eq hN] with ω hw
  simp only [Pi.sub_apply,field,profileVersion,hw,bandAt,le_refl]

/-- U_L, chosen independently of p, of the time horizon, and of P. -/
def bandLimit (N : Kernel Ω (Atom (Space 2))) (α β L : ℝ) (q : SpaceTime 2) (ω : Ω) : ℝ :=
  max 0 (liminf (fun k => m.bandAt N α β (level L k) L q ω) atTop)

theorem bandLimit_meas : Measurable fun u : SpaceTime 2 × Ω => m.bandLimit N α β L u.1 u.2 :=
  measurable_const.max (Measurable.liminf (fun k =>
    m.bandAt_meas (N:=N) (α:=α) (β:=β) (b:=level L k) (L:=L)))

theorem bandLimit_at (q : SpaceTime 2) : Measurable (m.bandLimit N α β L q) := by
  have h := (m.bandLimit_meas (N:=N) (α:=α) (β:=β) (L:=L)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  exact h

omit [IsSFiniteKernel N] in
theorem bandLimit_nonneg (q : SpaceTime 2) (ω : Ω) : 0 ≤ m.bandLimit N α β L q ω :=
  le_max_left _ _

theorem bandLimit_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, Tendsto (fun k => m.bandAt N α β (level L k) L q ω)
      atTop (𝓝 (m.bandLimit N α β L q ω)) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal (hα.trans hp).le
  have he := ae_geometric (P:=P) (F:=fun b => m.bandAt N α β b L q)
    hL hp1 (div_pos (sub_pos.mpr hp) hp0) (bound_nonneg m (α:=α) (β:=β) (L:=L) (p:=p) (T:=q.1))
    (fun b => m.bandAt_at q)
    (fun _ _ ha hab hb => m.bandAt_cauchy hN hα hβ ha hab hb hp hp2 q hq)
  filter_upwards [he] with ω h
  obtain ⟨l,hl⟩ := h
  have hnn : 0 ≤ l := ge_of_tendsto' hl fun k => ENNReal.toReal_nonneg
  unfold bandLimit
  rw [hl.liminf_eq,max_eq_right hnn]
  exact hl

/-- The actual field at any b ∈ (0,L] has the same error bound as the
two-cutoff comparison, even for b outside the defining sequence. -/
theorem band_error (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    eLpNorm (m.bandAt N α β b L q - m.bandLimit N α β L q) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cutoff.bound m α β L p q.1 * b^((p-α)/p)) := by
  have hL := hb.trans_le hbL
  rw [eLpNorm_sub_comm]
  refine Lp.eLpNorm_le_of_ae_tendsto (u:=atTop)
    (f:=fun k => m.bandAt N α β (level L k) L q - m.bandAt N α β b L q) ?_
    (fun k => ((m.bandAt_at q).sub (m.bandAt_at q)).aestronglyMeasurable)
    ((m.bandLimit_at q).sub (m.bandAt_at q)).aestronglyMeasurable ?_
  · filter_upwards [(level_zero L).eventually_lt_const hb] with k hk
    exact m.bandAt_cauchy hN hα hβ (level_pos hL k) hk.le hbL hp hp2 q hq
  · filter_upwards [m.bandLimit_ae hN hα hβ hL hp hp2 q hq] with ω h
    exact h.sub_const _

theorem bandLimit_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    eLpNorm (m.bandLimit N α β L q) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Cutoff.bound m α β L p q.1) := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u:=atTop)
    (f:=fun k => m.bandAt N α β (level L k) L q)
    (Eventually.of_forall fun k =>
      m.bandAt_bound hN hα hβ (level_pos hL k) (level_le hL.le k) hp hp2 q hq)
    (fun k => (m.bandAt_at q).aestronglyMeasurable) (m.bandLimit_at q).aestronglyMeasurable
    (m.bandLimit_ae hN hα hβ hL hp hp2 q hq)

end Profile
end NonlinearEW.White
