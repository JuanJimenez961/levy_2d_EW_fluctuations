import NonlinearEW.CellResponse

/-! Distribution functions of tested solutions with softened jumps. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {J : (Fin 2 → ℝ) → ℝ≥0∞} {t : ℝ}

namespace Response
variable (b : Response α)

def obs (J : (Fin 2 → ℝ) → ℝ≥0∞) (t : ℝ) (m : Config) :=
  ∫⁻ x, J x * b.series m (t,x)

attribute [local irreducible] series

theorem joint (N : Kernel Ω Point) [IsSFiniteKernel N] (hJ : Measurable J) (t : ℝ) :
    Measurable (uncurry fun (ω : Ω) x => J x * b.series (N ω) (t,x)) := by
  have h := (b.series_meas N).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst :
    Measurable fun u : Ω × (Fin 2 → ℝ) => ((t,u.2),u.1))
  exact (hJ.comp measurable_snd).mul h

theorem obs_finite (hN : SatisfiesMecke N P (intensity 2 α)) (ht : 0 ≤ t)
    (hJ : Measurable J) (hi : (∫⁻ x, J x) ≠ ∞) :
    ∀ᵐ ω ∂P, b.obs J t (N ω) < ∞ := by
  have h := b.joint N hJ t
  refine ae_lt_top (h.lintegral_prod_right (ν:=volume)) ?_
  unfold obs
  rw [lintegral_lintegral_swap h.aemeasurable]
  convert hi using 1
  apply lintegral_congr
  intro x
  have hu := (b.series_meas N).comp (measurable_const.prodMk measurable_id :
    Measurable fun ω : Ω => ((t,x),ω))
  have hm : Measurable (fun ω => b.series (N ω) (t,x)) := hu
  rw [lintegral_const_mul _ hm, b.mean hN _ ht,mul_one]

theorem approximate (hJ : Measurable J) (hi : (∫⁻ x, J x) ≠ ∞) (t : ℝ) :
    ∃ e : ℕ → Expr, ∀ m : Config, SFinite m →
      Tendsto (fun i => (e i).eval b.w m) atTop (𝓝 (b.obs J t m)) := by
  let C := ENNReal.ofReal (Real.exp (-(b.drift*(t-0))))
  let A := fun x => J x * C
  have hA : Measurable A := hJ.mul measurable_const
  have hf : (∫⁻ x, A x) ≠ ∞ := by
    unfold A
    rw [lintegral_mul_const _ hJ]
    exact ENNReal.mul_ne_top hi ENNReal.ofReal_ne_top
  choose e he using fun k => (iterate_simple b.wm k).tested hA hf t
  refine ⟨e,fun m hm => ?_⟩
  simp_rw [← he]
  have hmo : Monotone (fun i x => A x * iterate b.w i m (t,x)) :=
    fun _ _ h x => mul_le_mul' le_rfl (iterate_mono b.w h m (t,x))
  have hmeas (k : ℕ) : Measurable (fun x => A x * iterate b.w k m (t,x)) :=
    hA.mul (((iterate_simple b.wm k).meas m).comp (measurable_const.prodMk measurable_id))
  have heq : b.obs J t m = ⨆ i, ∫⁻ x, A x * iterate b.w i m (t,x) := by
    rw [← lintegral_iSup hmeas hmo]
    apply lintegral_congr
    intro x
    rw [← ENNReal.mul_iSup, iterate_limit b.wm, series, sol, ← mul_assoc]
  rw [heq]
  exact tendsto_atTop_iSup (fun i j h => lintegral_mono (hmo h))

end Response

theorem soft_mix (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 ≤ β) (hd : 0 < δ) (ht : 0 ≤ t)
    (hJ : Measurable J) (hi : (∫⁻ x, J x) ≠ ∞) :
    Mix P (fun ω => ((softened ha hb hd).obs J t (N ω)).toReal) := by
  let b := softened ha hb hd
  obtain ⟨e,he⟩ := b.approximate hJ hi t
  have hm : Measurable (fun ω => b.obs J t (N ω)) := (b.joint N hJ t).lintegral_prod_right
  apply mix_of_inMeasure hm.ennreal_toReal.aemeasurable (fun i => (e i).mix hN ha hb hd)
  refine tendstoInMeasure_of_tendsto_ae
    (fun i => ((Expr.eval_meas b.wm (e i)).comp N.measurable).ennreal_toReal.aestronglyMeasurable) ?_
  filter_upwards [b.obs_finite hN ht hJ hi] with ω hω
  exact (ENNReal.tendsto_toReal hω.ne).comp (he (N ω) inferInstance)

end NonlinearEW.Cells
