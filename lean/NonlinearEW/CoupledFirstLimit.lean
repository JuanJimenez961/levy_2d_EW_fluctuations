import NonlinearEW.CoupledFirstBound
import NonlinearEW.PositiveSchedule

/-!
# The deterministic loss tends to zero

Only positivity of the limiting coupling is needed in the input
estimate. Subcriticality enters through the choice of the schedule.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}

lemma ratio_eq (ha : 1 < α) (hb : α < 2) (hβ : 0 < β) (hk : 0 < κ)
    (hc : α * β ^ α = κ * (2-α)^2) :
    ratio α β κ = exp (((2-α) * log κ - smallScale (2-α)) / (2*α)) := by
  have ht := sub_pos.mpr hb
  have hα := zero_lt_one.trans ha
  have hq := noiseScale_pos ha hb
  have hp := mul_pos hk ht
  have he := congrArg log hc
  rw [log_mul hα.ne' (Real.rpow_pos_of_pos hβ _).ne',log_rpow hβ,
    log_mul hk.ne' (pow_pos ht _).ne',log_pow,Nat.cast_ofNat] at he
  have hf := congrArg log (noiseScale_pow ha hb)
  rw [log_rpow hq,log_div ht.ne' hα.ne'] at hf
  have hr : 0 < ratio α β κ :=
    div_pos (mul_pos (inv_pos.mpr (sqrt_pos_of_pos hp)) hβ) hq
  refine (exp_log hr).symm.trans (congrArg exp ?_)
  rw [ratio,normalizer,log_div (mul_pos (inv_pos.mpr (sqrt_pos_of_pos hp)) hβ).ne' hq.ne',
    log_mul (inv_pos.mpr (sqrt_pos_of_pos hp)).ne' hβ.ne',log_inv,
    log_sqrt hp.le,log_mul hk.ne' ht.ne',smallScale,ell]
  field_simp
  linarith

section
variable {A D K : ℕ → ℝ} {G T k : ℝ}
    (B : Test 2) (s : Schedule G T 0 1)

lemma ratio_limit
    (ha : ∀ᶠ n in atTop, 1 < A n) (hb : ∀ᶠ n in atTop, A n < 2)
    (hβ : ∀ᶠ n in atTop, 0 < D n)
    (hc : ∀ᶠ n in atTop, A n * D n ^ (A n) = K n * (2-A n)^2)
    (h : Tendsto A atTop (𝓝 2)) (hk : Tendsto K atTop (𝓝 k)) (hk₀ : 0 < k) :
    Tendsto (fun n => ratio (A n) (D n) (K n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 2-A n) atTop (𝓝 0) := by simpa using h.const_sub 2
  have ht' : Tendsto (fun n => 2-A n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hb.mono fun _ hn => sub_pos.mpr hn⟩
  have hr := (((ht.mul (hk.log hk₀.ne')).sub (smallScale_tendsto.comp ht')).div
    (h.const_mul 2) (by norm_num)).rexp
  rw [zero_mul,sub_zero,zero_div,exp_zero] at hr
  refine hr.congr' ?_
  filter_upwards [ha,hb,hβ,hc,hk.eventually_const_lt hk₀] with n h₁ h₂ h₃ h₄ h₅
  exact (ratio_eq h₁ h₂ h₃ h₅ h₄).symm

theorem loss_limit_general {R b : ℕ → ℝ} {M : ℝ}
    (ha : ∀ᶠ n in atTop, 1 < A n) (hb : ∀ᶠ n in atTop, A n < 2)
    (hβ : ∀ᶠ n in atTop, 0 < D n)
    (hc : ∀ᶠ n in atTop, A n * D n ^ (A n) = K n * (2-A n)^2)
    (h : Tendsto A atTop (𝓝 2)) (hk : Tendsto K atTop (𝓝 k)) (hk₀ : 0 < k)
    (hM : 0 < M) (hR : Tendsto (fun n => D n * R n) atTop (𝓝 M))
    (hm : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => loss B (A n) (D n) (K n) (R n) (b n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 2-A n) atTop (𝓝 0) := by simpa using h.const_sub 2
  have hr := ratio_limit ha hb hβ hc h hk hk₀
  have hf : Tendsto (fun n => fraction (A n) (D n) (R n) (b n)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero,mul_zero,neg_zero,exp_zero,one_mul] using!
      (hR.rpow ht (Or.inl hM.ne')).mul (hm.const_mul 2).neg.rexp
  have hp := ((hf.div hr one_ne_zero).min hr).const_mul 2
  have hx := (((hf.add_const 1).sub hp).const_mul (B.variance:ℝ)).sqrt
  have hy := ((ht.div (h.sub_const 1) (by norm_num)).const_mul (∫ q, |B.val q|)).const_mul 2
  simpa only [div_one,min_self,mul_one,one_add_one_eq_two,sub_self,mul_zero,sqrt_zero,
    zero_div,add_zero] using! hx.add hy

include s in
theorem loss_limit_eventually
    (ha : ∀ᶠ n in atTop, 1 < A n) (hb : ∀ᶠ n in atTop, A n < 2)
    (hβ : ∀ᶠ n in atTop, 0 < D n)
    (hc : ∀ᶠ n in atTop, A n * D n ^ (A n) = K n * (2-A n)^2)
    (h : Tendsto A atTop (𝓝 2)) (hk : Tendsto K atTop (𝓝 k)) (hk₀ : 0 < k) :
    Tendsto (fun n => loss B (A n) (D n) (K n) (minimumCap T G / D n)
      (s.mesh.margin (2-A n))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 2-A n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.const_sub 2,hb.mono fun _ hn => sub_pos.mpr hn⟩
  refine loss_limit_general B ha hb hβ hc h hk hk₀
    (zero_lt_one.trans_le (minimumCap_one T G)) ?_ ?_
  · exact tendsto_const_nhds.congr' (hβ.mono fun _ hn => (Schedule.cap_eq hn T G).symm)
  · simpa only [mul_zero] using! (smallScale_tendsto.comp ht).const_mul s.mesh.Q

theorem loss_limit
    (ha : ∀ n, 1 < A n) (hb : ∀ n, A n < 2)
    (hβ : ∀ n, 0 < D n)
    (hc : ∀ n, A n * D n ^ (A n) = K n * (2-A n)^2)
    (h : Tendsto A atTop (𝓝 2)) (hk : Tendsto K atTop (𝓝 k)) (hk₀ : 0 < k) :
    Tendsto (fun n => loss B (A n) (D n) (K n) (minimumCap T G / D n)
      (s.mesh.margin (2-A n))) atTop (𝓝 0) :=
  loss_limit_eventually B s (Eventually.of_forall ha) (Eventually.of_forall hb)
    (Eventually.of_forall hβ) (Eventually.of_forall hc) h hk hk₀

end

end NonlinearEW.CoupledFirst
