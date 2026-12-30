import NonlinearEW.OrderedDecay

/-!
# Quantitative left sums for the integrated series

The derivative of the log variance along the exponential clock is
the negative free series. Monotonicity brackets each interval, so both
the discretization error and the tail are bounded by a constant times
the strength times τ.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (A C U critical radius variance density ell smallScale minimumCap
  subcritical Schedule Mesh Ready Region)
variable {G D c t s b τ α β κ M : ℝ} {i j m J : ℕ}

def potential (κ : ℝ) := A (κ/(4*π))
def speed (κ : ℝ) := C (κ/(4*π))
def slope (G : ℝ) := Positive.variance G / (4*π)

lemma speed_eq (κ : ℝ) : speed κ = slope κ * κ := by
  rw [speed,← Positive.density_mul,slope,Positive.variance]
  ring

lemma slope_pos (hG : G ∈ Ioo 0 critical) : 0 < slope G :=
  div_pos (Positive.variance_pos ⟨hG.1.le,hG.2⟩) (by positivity)

lemma potential_pos (hk : κ ∈ Ioo 0 critical) : 0 < potential κ :=
  Positive.A_pos (subcritical hk)

lemma potential_le (hk : κ ∈ Ioo 0 critical) : potential κ ≤ speed κ := by
  have hz := subcritical hk
  refine (Positive.A_le_mul_U hz).trans ?_
  rw [speed,← Positive.density_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (Positive.U_le_density hz) hz.1.le

lemma speed_le (hG : G ∈ Ioo 0 critical) (hk : 0 < κ) (hu : κ ≤ G) :
    speed κ ≤ slope G * κ := by
  have hv := Positive.strictMonoOn_variance.monotoneOn
    (show κ ∈ Ico 0 critical from ⟨hk.le,hu.trans_lt hG.2⟩) ⟨hG.1.le,hG.2⟩ hu
  rw [speed_eq]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (by positivity)) hk.le

lemma attenuate_inside (hk : κ ∈ Ioo 0 critical) (hτ : 0 ≤ τ) (j : ℕ) :
    attenuate κ τ j ∈ Ioo 0 critical :=
  ⟨attenuate_pos hk.1 τ _,(attenuate_le hk.1.le hτ j).trans_lt hk.2⟩

lemma speed_mono : StrictMonoOn speed (Ioo 0 critical) := by
  intro x hx y hy hxy
  exact Positive.strictMonoOn_C (subcritical hx) (subcritical hy)
    (div_lt_div_of_pos_right hxy (by positivity))

lemma clock_inside (hk : κ ∈ Ioo 0 critical) (hs : 0 ≤ s) :
    κ * exp (-s) ∈ Ioo 0 critical :=
  ⟨mul_pos hk.1 (exp_pos _),(mul_le_of_le_one_right hk.1.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans_lt hk.2⟩

lemma clock_deriv (hk : κ ∈ Ioo 0 critical) (hs : 0 ≤ s) :
    HasDerivAt (fun u => potential (κ*exp (-u))) (-speed (κ*exp (-s))) s := by
  have hx := subcritical (clock_inside hk hs)
  have hd : HasDerivAt (fun u => κ*exp (-u)/(4*π)) (-(κ*exp (-s)/(4*π))) s := by
    simpa only [Pi.neg_apply,mul_neg_one,mul_one,mul_neg,neg_div] using
      (((hasDerivAt_id' s).neg.exp.const_mul κ).div_const (4*π))
  have he := (Positive.hasDerivAt_A hx).comp s hd
  rw [mul_neg,div_mul_cancel₀ _ hx.1.ne'] at he
  exact he

theorem clock_bracket (hk : κ ∈ Ioo 0 critical) (hτ : 0 < τ) :
    speed (κ*exp (-τ)) * τ ≤ potential κ - potential (κ*exp (-τ)) ∧
    potential κ - potential (κ*exp (-τ)) ≤ speed κ * τ := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun u => potential (κ*exp (-u)))
    (fun u => -speed (κ*exp (-u))) hτ
    (fun _ hu => (clock_deriv hk hu.1).continuousAt.continuousWithinAt)
    (fun _ hu => clock_deriv hk hu.1.le)
  simp only [neg_zero,exp_zero,mul_one,sub_zero,eq_div_iff hτ.ne',neg_mul] at he
  have h₁ := speed_mono (clock_inside hk hτ.le) (clock_inside hk hs.1.le)
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg hs.2)) hk.1)
  have h₂ := speed_mono (clock_inside hk hs.1.le) hk
    (mul_lt_of_lt_one_right hk.1 (exp_lt_one_iff.mpr (neg_neg_of_pos hs.1)))
  constructor <;> linarith [mul_lt_mul_of_pos_right h₁ hτ,mul_lt_mul_of_pos_right h₂ hτ]

lemma left_sum (hk : κ ∈ Ioo 0 critical) (hτ : 0 < τ) (J : ℕ) :
    potential κ - potential (attenuate κ τ J) ≤
      ∑ j ∈ Finset.range J, speed (attenuate κ τ j) * τ ∧
    (∑ j ∈ Finset.range J, speed (attenuate κ τ j) * τ) ≤ potential κ + speed κ * τ := by
  let f (j : ℕ) := potential (attenuate κ τ j)
  let g (j : ℕ) := speed (attenuate κ τ j) * τ
  have he (j) : g (j+1) ≤ f j - f (j+1) ∧ f j - f (j+1) ≤ g j := by
    unfold f g
    rw [attenuate_step]
    exact clock_bracket (attenuate_inside hk hτ.le _) hτ
  have hl := Finset.sum_le_sum (s:=Finset.range J) fun i _ => (he i).2
  have hu := Finset.sum_le_sum (s:=Finset.range J) fun i _ => (he i).1
  rw [Finset.sum_range_sub'] at hl hu
  have hh := Finset.sum_range_sub' g J
  rw [Finset.sum_sub_distrib] at hh
  have hf : f 0 = potential κ := by simp [f,attenuate_zero]
  have hg : g 0 = speed κ*τ := by simp [g,attenuate_zero]
  have hp : 0 < f J := potential_pos (attenuate_inside hk hτ.le _)
  have hq : 0 < g J := mul_pos (Positive.C_pos (subcritical
    (attenuate_inside hk hτ.le _))) hτ
  refine ⟨by rwa [hf] at hl,?_⟩
  change ∑ j ∈ Finset.range J, g j ≤ _
  linarith

theorem riemann (hG : G ∈ Ioo 0 critical) (hk : 0 < κ) (hu : κ ≤ G) (hτ : 0 < τ) :
    |potential κ - ∑ j ∈ Finset.range (length τ), speed (attenuate κ τ j)*τ| ≤
      slope G * (κ*τ) := by
  obtain ⟨hl,hr⟩ := left_sum ⟨hk,hu.trans_lt hG.2⟩ hτ (length τ)
  have hi := attenuate_inside ⟨hk,hu.trans_lt hG.2⟩ hτ.le (length τ)
  have ht := (potential_le hi).trans ((speed_le hG hi.1
    ((attenuate_le hk.le hτ.le _).trans hu)).trans
      (mul_le_mul_of_nonneg_left (attenuate_tail hk.le hτ) (slope_pos hG).le))
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right (speed_le hG hk hu) hτ.le],
    by linarith⟩

end Rate
end NonlinearEW.Ordered
