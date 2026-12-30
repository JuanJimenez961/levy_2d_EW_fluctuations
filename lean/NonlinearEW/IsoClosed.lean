import NonlinearEW.IsoPast

/-! Independence from a fixed variable is preserved under convergence in mean square. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma continuous_cf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {x : ℕ → Ω → E} {y : Ω → E} (hx : ∀ n, Measurable (x n))
    (hy : Measurable y) (ht : ∀ᵐ ω ∂P, Tendsto (fun n => x n ω) atTop (𝓝 (y ω)))
    (L : StrongDual ℝ E) :
    Tendsto (fun n => charFunDual (P.map (x n)) L) atTop (𝓝 (charFunDual (P.map y) L)) := by
  let v (z : E) := Complex.exp ((L z:ℂ) * Complex.I)
  have hv : Continuous v := by unfold v; fun_prop
  have he (z : Ω → E) (hz : Measurable z) :
      charFunDual (P.map z) L = ∫ ω, v (z ω) ∂P :=
    integral_map hz.aemeasurable hv.measurable.aestronglyMeasurable
  simp only [he _ (hx _),he y hy]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hv.measurable.comp (hx n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun _ => Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · exact ht.mono fun _ h => (hv.tendsto _).comp h

lemma independent_limit {x : ℕ → Lp ℝ 2 P} {y : Lp ℝ 2 P} (h : Tendsto x atTop (𝓝 y))
    {Z : Ω → ℝ} (hz : Measurable Z) (hi : ∀ n, IndepFun Z (x n) P) :
    IndepFun Z y P := by
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hm (v : Lp ℝ 2 P) := (Lp.stronglyMeasurable v).measurable
  rw [indepFun_iff_charFunDual_prod hz.aemeasurable (hm y).aemeasurable]
  intro L
  have h1 := continuous_cf (fun n => hz.prodMk (hm (x (p n)))) (hz.prodMk (hm y))
    (hp.mono fun ω hω => tendsto_const_nhds.prodMk_nhds hω) L
  have h2 := continuous_cf (fun n => hm (x (p n))) (hm y) hp
    (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))
  apply tendsto_nhds_unique h1
  apply (tendsto_const_nhds.mul h2).congr'
  exact Eventually.of_forall fun n =>
    ((indepFun_iff_charFunDual_prod hz.aemeasurable (hm (x (p n))).aemeasurable).mp (hi (p n)) L).symm

end NonlinearEW.Canonical
