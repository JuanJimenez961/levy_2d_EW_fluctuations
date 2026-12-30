import NonlinearEW.OrderedQuadratic

/-!
# The integrated block variance series

Integrating the free series divided by its argument yields A. This
identifies the variance recovered when the polynomial cutoff and the
logarithmic block width increase and the fixed positive margin
decreases.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (A C U radius critical subcritical strictMass totalMass zParam
  fromLog fixedUpper)
open Real
variable {z g G ρ τ t b K α κ M : ℝ} {m n i j J : ℕ}

lemma derivative_series (hz : z ∈ Ioo 0 radius) :
    HasSum (fun n : ℕ => Positive.d (n+1) * z^n) (C z/z) := by
  have hi := (hasSum_nat_add_iff' 1).mpr (Positive.free_series hz)
  simp only [Finset.sum_range_one,Positive.d_zero,zero_mul,sub_zero] at hi
  have he (n : ℕ) : Positive.d (n+1) * z ^ (n+1) / z = Positive.d (n+1) * z^n := by
    rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hz.1.ne']
  simpa only [he,C] using hi.div_const z

def logCoefficient (z : ℝ) (n : ℕ) := Positive.d (n+1) * z^(n+1) / ((n:ℝ)+1)

lemma logCoefficient_nonneg (hz : 0 ≤ z) (n : ℕ) : 0 ≤ logCoefficient z n :=
  div_nonneg (mul_nonneg (Positive.d_nonneg _) (pow_nonneg hz _)) (by positivity)

lemma integrated_series (hz : z ∈ Ioo 0 radius) :
    HasSum (logCoefficient z) (∫ r in (0:ℝ)..z, C r/r) := by
  let f := fun n : ℕ => fun r : ℝ => Positive.d (n+1) * r^n
  have he : logCoefficient z = fun n => ∫ r in (0:ℝ)..z, f n r := by
    funext n
    rw [logCoefficient,show f n = _ from rfl,intervalIntegral.integral_const_mul,
      integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,mul_div_assoc]
  rw [he]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (F:=f)
    (fun n _ => f n z) (fun n => by unfold f; fun_prop) ?_
    (ae_of_all _ fun _ _ => (derivative_series hz).summable) intervalIntegrable_const ?_
  · intro n
    filter_upwards with r
    rw [uIoc_of_le hz.1.le]
    intro hr
    have h₁ := Positive.d_nonneg (n+1)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁ (pow_nonneg hr.1.le n))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 n) h₁
  · filter_upwards with r
    rw [uIoc_of_le hz.1.le]
    intro hr
    exact derivative_series ⟨hr.1,hr.2.trans_lt hz.2⟩

theorem log_series (hz : z ∈ Ioo 0 radius) : HasSum (logCoefficient z) (A z) := by
  have hs := integrated_series hz
  have hp : 0 < ∫ r in (0:ℝ)..z, C r/r := by
    rw [← hs.tsum_eq]
    refine lt_of_lt_of_le ?_ (hs.summable.le_tsum 0 (fun i _ => logCoefficient_nonneg hz.1.le i))
    simpa [logCoefficient] using hz.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f:=A)
    (f':=fun r => C r/r) hz.1
    (fun r hr => Positive.hasDerivAt_A ⟨hr.1,hr.2.trans hz.2⟩)
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero hp.ne') Positive.tendsto_A_zero
    ((Positive.continuousAt_A hz).tendsto.mono_left nhdsWithin_le_nhds)
  rw [he,sub_zero] at hs
  exact hs

def captured (g K b : ℝ) (m : ℕ) :=
  K/(K+1) * ∑ i ∈ Finset.range m, logCoefficient (g/(4*π)) i * exp (-(2*b))^(i+1)

lemma captured_margin (g K : ℝ) (m : ℕ) :
    Tendsto (fun b => captured g K b m) (𝓝[>] 0)
      (𝓝 (K/(K+1) * ∑ i ∈ Finset.range m, logCoefficient (g/(4*π)) i)) := by
  have he : Continuous (fun b => captured g K b m) := by unfold captured; fun_prop
  simpa [captured] using he.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto

lemma width_tendsto :
    Tendsto (fun K : ℝ => K/(K+1)) atTop (𝓝 1) := by
  have he := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
    (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))))
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub he
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
  simp only [comp_apply,id]
  field_simp
  ring

theorem captured_near (hg : g ∈ Ioo 0 critical) {V : Set ℝ}
    (hV : V ∈ 𝓝 (A (g/(4*π)))) :
    ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ b : ℝ, 0 < b ∧ captured g K b m ∈ V := by
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp hV
  obtain ⟨m,hm⟩ := ((log_series (subcritical hg)).tendsto_sum_nat.eventually
    (ho.mem_nhds hw)).exists
  have hk := width_tendsto.mul_const (∑ i ∈ Finset.range m, logCoefficient (g/(4*π)) i)
  rw [one_mul] at hk
  obtain ⟨K,hK,hK'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hk.eventually (ho.mem_nhds hm))).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((captured_margin g K m).eventually (ho.mem_nhds hK'))).exists
  exact ⟨m,K,hK,b,hb,hW hb'⟩

end NonlinearEW.Ordered
