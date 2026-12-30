import NonlinearEW.ExpansionDominate

/-! Convergence of the two mixed expectations on the original probability space. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y J S : ℕ → Ω → ℝ} {y j s B : Ω → ℝ}

structure Common (P : Measure Ω) (Y J S : ℕ → Ω → ℝ) (y j s B : Ω → ℝ) : Prop where
  int : Integrable B P
  obs : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω))
  lin : ∀ᵐ ω ∂P, Tendsto (fun n => J n ω) atTop (𝓝 (j ω))
  quad : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (s ω))
  bound : ∀ n, ∀ᵐ ω ∂P, S n ω ^ 2 ≤ B ω

lemma common (hy : TendstoInMeasure P Y atTop y)
    (hj : Approximation P J j) (hs : Approximation P S s) :
    ∃ (r : ℕ → ℕ) (A : Ω → ℝ), Tendsto r atTop atTop ∧
      Common P (Y ∘ r) (J ∘ r) (S ∘ r) y j s A := by
  obtain ⟨a,A,ha,hi,hA⟩ := hs.dominate
  obtain ⟨b,hb,hb'⟩ := (hy.comp ha).exists_seq_tendsto_ae
  obtain ⟨c,hc,hc'⟩ := (hj.in_measure.comp (ha.comp hb.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨d,hd,hd'⟩ := (hs.in_measure.comp ((ha.comp hb.tendsto_atTop).comp
    hc.tendsto_atTop)).exists_seq_tendsto_ae
  have hcd := hc.tendsto_atTop.comp hd.tendsto_atTop
  exact ⟨a ∘ b ∘ c ∘ d,A,ha.comp (hb.tendsto_atTop.comp hcd),hi,
    hb'.mono (fun _ h => h.comp hcd),hc'.mono (fun _ h => h.comp hd.tendsto_atTop),
    hd',fun n => hA (b (c (d n)))⟩

variable [IsProbabilityMeasure P] {C : ℝ} {f d e : ℝ → ℝ}

lemma bounded_conv (hm : ∀ n, Measurable (Y n))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hc : Continuous f) (hf : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ ω, f (Y n ω) ∂P) atTop (𝓝 (∫ ω, f (y ω) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hc.measurable.comp (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => hf _)
    (hy.mono fun _ h => hc.continuousAt.tendsto.comp h)

lemma Common.mixed (H : Common P Y J S y j s B)
    (hm : ∀ n, Measurable (J n)) (hs : ∀ n, Measurable (S n))
    {g : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ x, |g x| ≤ 1+x^2)
    (hc : Continuous d) (hd : ∀ x, |d x| ≤ C) :
    Tendsto (fun n => ∫ ω, g (S n ω) * d (J n ω) ∂P) atTop
      (𝓝 (∫ ω, g (s ω) * d (j ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => (1+B ω)*C)
    (fun n => ((hg.measurable.comp (hs n)).mul
      (hc.measurable.comp (hm n))).aestronglyMeasurable)
    (((integrable_const _).add H.int).mul_const _) ?_ ?_
  · intro n
    filter_upwards [H.bound n] with ω hω
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul ((hg' _).trans (by gcongr)) (hd _) (abs_nonneg _)
      (by linarith [sq_nonneg (S n ω)])
  · filter_upwards [H.lin,H.quad] with ω hj hs'
    exact (hg.continuousAt.tendsto.comp hs').mul (hc.continuousAt.tendsto.comp hj)

lemma Common.error_limit (H : Common P Y J S y j s B)
    (hy : ∀ n, Measurable (Y n)) (hj : ∀ n, Measurable (J n)) (hs : ∀ n, Measurable (S n))
    (h : Smooth f d e C) (hf : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => error P f d e (Y n) (J n) (S n)) atTop (𝓝 (error P f d e y j s)) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun x => (h.second x).continuousAt
  have he : Continuous e := (LipschitzWith.of_dist_le_mul (K:=⟨C,h.nn⟩) (fun x y =>
    by simp only [Real.dist_eq];exact h.lip x y)).continuous
  have h₁ := (bounded_conv hy H.obs hc hf).sub (bounded_conv hj H.lin hc hf)
  have h₂ := H.mixed hj hs (g:=id) continuous_id (fun x => by
    change |x| ≤ _
    nlinarith [sq_nonneg (1 - |x|),sq_abs x]) hd h.bd
  have h₃ := H.mixed hj hs (g:=fun x => x^2/2) (by fun_prop) (fun x => by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg x]) he h.be
  exact (h₁.sub h₂).sub h₃

end NonlinearEW.Sharp.Expansion
