import NonlinearEW.FlatSmall

open MeasureTheory ProbabilityTheory StablePAM Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

/-- The bracket in the solution estimate of Proposition 4.1. -/
def errorScale (a b : ℝ) :=
  (2-a) + strength a b / ((a-1) * fluctScale a b) +
    (g a (strength a b) * fluctScale a b ^ (a-mid a)) ^ (1/mid a)

def Probe.weight (D : Probe) :=
  (∫ x, ‖D.data.o.terminal x‖) * 4 * D.data.o.time * D.data.o.C

private theorem expand (D : Probe) {a b : ℝ} (ha : 1<a) (hb : a<2) (hp : 0<b) (hs : b≤1) :
    2 * D.data.oneCost a b (mid a) / fluctScale a b =
    (2*D.weight) * (strength a b / ((a-1) * fluctScale a b)) +
    (2*D.data.testFactor a ^ (1/mid a)) *
      (g a (strength a b) * fluctScale a b ^ (a-mid a)) ^ (1/mid a) := by
  have hk := strength_pos ha hp
  have ht := sub_pos.mpr hb
  have hσ := fluctScale_pos ha hb hp
  have he : fluctScale a b ^ a = strength a b / (2-a) := scale_pow ha hb hk.le
  have h₀ := (zero_lt_one.trans ha).trans (mid_left hb)
  have hn := D.data.o.nn
  have hc := D.data.o.pos
  have hl : 0 ≤ ∫ x, ‖D.data.o.terminal x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hf : 0 ≤ D.data.testFactor a := by
    unfold Data.testFactor factor
    positivity [heatChaosHp_pos (d:=2) h₀]
  have hσ' := Real.rpow_pos_of_pos hσ (mid a)
  rw [mul_div_assoc, D.data.oneCost_eq ha hb hp hs, ← Data.markAdjustment ha hb hk,
    show scale a (strength a b) = fluctScale a b from rfl,
    Real.mul_rpow hf (div_nonneg (mul_nonneg (div_pos hk ht).le (g_pos hb hk).le) hσ'.le), Real.rpow_sub hσ, Real.rpow_one, he,
    Real.rpow_sub hσ, he]
  change _ * (_ + _ * (_ / fluctScale a b ^ mid a) ^ _) = _
  rw [mul_comm (strength a b / (2-a)), mul_div_assoc (g a _)]
  unfold Probe.weight
  field_simp

variable {α β : ℕ → ℝ}

theorem wasserstein_power (D : Probe)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
    (hv : 0 < D.data.o.asTest.variance) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤ ENNReal.ofReal (C * errorScale (α n) (β n)) := by
  have hc := cost_limit ha hb hβ h D.ht hg
  rw [mul_zero] at hc
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (2:ℝ)) := by
    simpa only [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have ht := ((D.data.testFactor_limit h).rpow
    ((tendsto_const_nhds (x:=(1:ℝ))).div hm (by norm_num)) (Or.inr (by norm_num))).const_mul 2
  let C := |D.steinCost| + |2*D.weight| + |2 * D.data.testFactor 2 ^ ((1:ℝ)/2)| + 1
  have h1 : D.steinCost ≤ C := by unfold C; linarith [le_abs_self D.steinCost, abs_nonneg (2*D.weight), abs_nonneg (2 * D.data.testFactor 2 ^ ((1:ℝ)/2))]
  have h2 : 2*D.weight ≤ C := by unfold C; linarith [abs_nonneg D.steinCost, le_abs_self (2*D.weight), abs_nonneg (2 * D.data.testFactor 2 ^ ((1:ℝ)/2))]
  have h3 : 2 * D.data.testFactor 2 ^ ((1:ℝ)/2) < C := by
    unfold C
    linarith [abs_nonneg D.steinCost, abs_nonneg (2*D.weight), le_abs_self (2 * D.data.testFactor 2 ^ ((1:ℝ)/2))]
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    h.eventually (lt_mem_nhds (show (3:ℝ)/2 < 2 by norm_num)),
    beta_small ha (strength_limit hb h hg), ht.eventually (gt_mem_nhds h3)] with n hn hn' hs he
  refine (wasserstein_bound D (hN n) hn'.le (mid_left (hb n)) (mid_right (hb n)) (hβ n)
    hn.le hv).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [expand D (ha n) (hb n) (hβ n) hs, errorScale, add_comm, mul_add C, mul_add C, add_assoc]
  have hk := strength_pos (ha n) (hβ n)
  have hσ := fluctScale_pos (ha n) (hb n) (hβ n)
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sub_pos.mpr (hb n)).le) (add_le_add
    (mul_le_mul_of_nonneg_right h2 (div_pos hk (mul_pos (sub_pos.mpr (ha n)) hσ)).le)
    (mul_le_mul_of_nonneg_right he.le (Real.rpow_nonneg (mul_nonneg (g_pos (hb n) hk).le
      (Real.rpow_nonneg hσ.le _)) _)))

theorem errorScale_limit (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    Tendsto (fun n => errorScale (α n) (β n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (2:ℝ)) := by
    simpa only [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have hτ := h.const_sub 2
  have hpow := (scale_limit hb h hg).rpow (h.sub_const 1) (Or.inr (by norm_num))
  have hlin := (hτ.div (h.sub_const 1) (by norm_num)).mul hpow
  have hE := (hτ.div (h.const_mul 2) (by norm_num)).const_sub 1
  have hh := hg.rpow hE (Or.inr (by norm_num))
  have hadj := (correction_limit hb h).rpow (tendsto_const_nhds (x:=(1:ℝ)/2))
    (Or.inl (by norm_num))
  have htop := (hh.mul hadj).rpow ((tendsto_const_nhds (x:=(1:ℝ))).div hm (by norm_num))
    (Or.inr (by norm_num))
  have ht := (hτ.add hlin).add htop
  rw [sub_self, zero_div, zero_mul, zero_div, sub_zero, Real.rpow_one, zero_mul,
    Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0), add_zero, add_zero] at ht
  refine ht.congr fun n => ?_
  simp only [Pi.div_apply, errorScale]
  have hk := strength_pos (ha n) (hβ n)
  have hσ := scale_pos (hb n) hk
  have hτ' := sub_pos.mpr (hb n)
  have he := scale_pow (ha n) (hb n) hk.le
  rw [← Data.markAdjustment (ha n) (hb n) hk,
    show fluctScale (α n) (β n) = scale (α n) (strength (α n) (β n)) from rfl,
    Real.rpow_sub hσ, Real.rpow_one, he, Real.rpow_sub hσ, he,
    mul_comm (strength (α n) (β n) / (2-α n)), mul_div_assoc (g (α n) _)]
  field_simp

end NonlinearEW.Flat
