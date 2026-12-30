import NonlinearEW.CutoffWeighted

/-!
# Compensated convolutions on finite bands

We evaluate the pathwise compensated integral at the finitized configuration.
This gives a jointly measurable field on configurations and preserves
invariance under adding atoms at or after the observation time.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff
variable {F G : Input} {r : ℝ}

def rawK (α β b L : ℝ) (F : Input) (q : SpaceTime 2) (n : Env) : ℝ :=
  compInt (fieldLink (weight β b L) 0 q F) (intensity 2 α) (finitize (intensity 2 α) n)

private lemma raw_meas (hF : Causal F) : Measurable (uncurry (rawK α β b L F)) := by
  let A := SpaceTime 2 × Env
  let κ : Kernel A (Atom (Space 2)) := (finitize (intensity 2 α)).comap Prod.snd measurable_snd
  let H := fun v : A => fun z : Atom (Space 2) =>
    fieldLink (weight β b L) 0 v.1 F z (κ v)
  have hm : Measurable (uncurry H) := by
    have h := (measurable_link heat (weight β b L) 0 measurable_heat (measurable_weight _ _ _)).comp
      (show Measurable fun u : (SpaceTime 2 × Env) × Atom (Space 2) => (u.1.1,u.2) from
        measurable_fst.fst.prodMk measurable_snd)
    have h' := hF.meas.comp (show Measurable fun u : A × Atom (Space 2) =>
      ((u.2.1,u.2.2.1),κ u.1) from
      (measurable_snd.fst.prodMk measurable_snd.snd.fst).prodMk (κ.measurable.comp measurable_fst))
    exact h.ennreal_toReal.mul h'
  have h₁ := StronglyMeasurable.integral_kernel_prod_right (κ:=κ) hm.stronglyMeasurable
  have h₂ := StronglyMeasurable.integral_kernel_prod_right
    (κ:=Kernel.const A (intensity 2 α)) hm.stronglyMeasurable
  exact h₁.measurable.sub h₂.measurable

private lemma raw_past (hF : Causal F) (q : SpaceTime 2) (z : Atom (Space 2)) (m : Env)
    (hz : q.1 ≤ z.1) : rawK α β b L F q (m + Measure.dirac z) = rawK α β b L F q m := by
  obtain ⟨D,h,e⟩ := finitize_add_dirac (intensity 2 α) m z
  unfold rawK
  rw [e]
  rcases h with rfl|rfl
  · rw [add_zero]
  let n := finitize (intensity 2 α) m
  let H := fieldLink (weight β b L) 0 q F
  let S := {u : Atom (Space 2) | u.1 < q.1}
  have hS : MeasurableSet S := measurable_fst measurableSet_Iio
  have he (u : Atom (Space 2)) : H u (n + Measure.dirac z) = H u n := by
    by_cases hu : u.1 < q.1
    · exact hF.pred q β b L u z n (hu.le.trans hz)
    · simp [H,fieldLink,link,hu]
  have hs (u : Atom (Space 2)) (hu : u ∉ S) : H u n = 0 := by
    simp [H,fieldLink,link,show ¬u.1 < q.1 from hu]
  change compInt H _ (n + Measure.dirac z) = compInt H _ n
  unfold compInt
  simp_rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=n+Measure.dirac z) hs,
    restrict_add_dirac_of_notMem hS n (not_lt.mpr hz : z ∉ S),
    setIntegral_eq_integral_of_forall_compl_eq_zero hs]

lemma Causal.raw (hF : Causal F) : Causal (rawK α β b L F) :=
  ⟨raw_meas hF,raw_past hF⟩

omit [IsSFiniteKernel N] in
lemma raw_eq (hN : SatisfiesMecke N P (intensity 2 α)) (q : SpaceTime 2) :
    sample N (rawK α β b L F) q =ᵐ[P]
      fun ω => compInt (fieldLink (weight β b L) 0 q F) (intensity 2 α) (N ω) := by
  filter_upwards [ae_finitize_eq hN] with ω h
  simp only [sample,rawK,h]

lemma raw_integrable (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : 1 < p) (hr : 0 ≤ r) (hT : 0 ≤ T) (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) :
    ∀ᵐ ω ∂P, let H := fun z => fieldLink (weight β b L) 0 q F z (N ω)
             Integrable H (N ω) ∧ Integrable H (intensity 2 α) :=
  ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink (measurable_weight _ _ _) _ _ hF.meas) (by simp) (hF.pred _ _ _ _)
    (first_finite hα hβ hb hbL hp hr hT hF hf q ht)

lemma raw_sub (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : 1 < p) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (hG : Causal G) (hg : weighted N P p r T G ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) :
    sample N (rawK α β b L F - rawK α β b L G) q =ᵐ[P]
      sample N (rawK α β b L (F-G)) q := by
  let J := fun V => fieldLink (weight β b L) 0 q V
  have he : J (F-G) = fun z n => J F z n - J G z n := by
    funext z n
    simp only [J,fieldLink,Pi.sub_apply,mul_sub]
  filter_upwards [ae_finitize_eq hN,raw_integrable hN hα hβ hb hbL hp hr hT hF hf q ht,
    raw_integrable hN hα hβ hb hbL hp hr hT hG hg q ht] with ω hn h₁ h₂
  simp only [sample,Pi.sub_apply,rawK,hn]
  dsimp only [J] at he
  rw [he,compInt_sub h₁.1 h₂.1 h₁.2 h₂.2]

/-- On nested bands the difference of the two convolutions of a fixed
field is the convolution on the omitted interval. -/
lemma raw_interval (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ L)
    (hp : 1 < p) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞) (q : SpaceTime 2) (ht : q.1 ≤ T) :
    sample N (rawK α β a L F - rawK α β b L F) q =ᵐ[P]
      sample N (rawK α β a b F) q := by
  let J := fun c d => fieldLink (weight β c d) 0 q F
  have he : J a b = fun z n => J a L z n - J b L z n := by
    funext z n
    by_cases h : z.2.2 ≤ b
    · have h₁ : weight β b L z.2.2 = 0 := indicator_of_notMem
        (fun e : z.2.2 ∈ Ioc b L => (not_lt.mpr h) e.1) _
      have h₂ : weight β a L z.2.2 = weight β a b z.2.2 := by
        simp only [weight,indicator,mem_Ioc,h,h.trans hb]
      simp [J,fieldLink,link,h₁,h₂]
    · have h₁ : weight β a b z.2.2 = 0 := indicator_of_notMem
        (fun e : z.2.2 ∈ Ioc a b => h e.2) _
      have h₂ : weight β a L z.2.2 = weight β b L z.2.2 := by
        simp only [weight,indicator,mem_Ioc,not_le.mp h,hab.trans_lt (not_le.mp h)]
      simp [J,fieldLink,link,h₁,h₂]
  filter_upwards [ae_finitize_eq hN,
    raw_integrable hN hα hβ ha (hab.trans hb) hp hr hT hF hf q ht,
    raw_integrable hN hα hβ (ha.trans_le hab) hb hp hr hT hF hf q ht] with ω hn h₁ h₂
  simp only [sample,Pi.sub_apply,rawK,hn]
  dsimp only [J] at he
  rw [he,compInt_sub h₁.1 h₂.1 h₁.2 h₂.2]

/-- Finite-band stochastic convolution, with the exact weighted coefficient. -/
theorem raw_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞) :
    weighted N P p r T (rawK α β b L F) ^ p ≤
      coefficient α β L p r T * weighted N P p r T F ^ p := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  rw [weighted_power hF.raw hp0]
  refine iSup_le fun u => ?_
  let q := u.val
  have ht := u.property.2
  have h := compInt_uniform (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink (measurable_weight β b L) 0 q hF.meas) (hF.pred q β b L)
    (first_finite hα hβ hb hbL (hα.trans hp) hr hT hF hf q ht) (hα.trans hp) hp2
  have h₁ := energy_bound (α:=α) (β:=β) (b:=b) (L:=L) hF hp0 hf q ht
  have h₂ := lintegral_weight_rpow_le (b:=L) (zero_lt_one.trans hα).le hβ hb.le hp
  have he := (raw_eq (β:=β) (b:=b) (L:=L) (F:=F) hN q).mono
    fun ω e => congrArg (fun x : ℝ => ‖x‖ₑ ^ p) e
  refine (mul_le_mul' le_rfl ((lintegral_congr_ae he).le.trans
    (h.trans (mul_le_mul' le_rfl (h₁.trans (mul_le_mul' h₂ le_rfl)))))).trans_eq ?_
  unfold coefficient
  rw [← one_mul (4 * _ * _ * _), ← factor_cancel (p*r) q.1]
  ac_rfl

end Cutoff
end NonlinearEW.White
