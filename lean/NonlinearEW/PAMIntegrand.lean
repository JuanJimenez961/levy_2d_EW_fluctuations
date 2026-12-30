import NonlinearEW.StableTests
import NonlinearEW.PAMClockLimit

/-! The actual heat kernel times the predictable full solution. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {N : Kernel Ω (Raw d)}
  {α β a : ℝ}

def heatFactor (β : ℝ) (q : SpaceTime d) (y : LevyIntegration.ST d) : ℝ :=
  if y.1 ∈ Ioo 0 q.1 then β * (heat (q.1 - y.1) q.2 y.2.ofLp).toReal else 0

def solution (α β : ℝ) (N : Kernel Ω (Raw d)) : Field d Ω :=
  fun t => predictableSolution α β N (t.1.1.toNNReal,t.2) t.1.2.ofLp

def integrand (α β : ℝ) (N : Kernel Ω (Raw d)) (q : SpaceTime d) : Field d Ω :=
  fun t => heatFactor β q t.1 * solution α β N t

theorem heat_meas (β : ℝ) (q : SpaceTime d) : Measurable (heatFactor β q) :=
  Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
    (measurable_const.mul (measurable_heat_comp (measurable_const.sub measurable_fst)
      measurable_const ((WithLp.measurable_ofLp 2 _).comp measurable_snd)).ennreal_toReal)
    measurable_const

theorem pred_le {F G : Filtration ℝ≥0 mΩ} (hle : F ≤ G) : F.predictable ≤ G.predictable :=
  measurableSpace_le_predictable_of_measurableSet
    (fun A h => measurableSet_predictable_singleton_bot_prod (hle _ A h))
    (fun i A h => measurableSet_predictable_Ioi_prod (hle i A h))

theorem pred_product (F : Filtration ℝ≥0 mΩ) :
    F.predictable ≤ inferInstanceAs (MeasurableSpace (ℝ≥0 × Ω)) :=
  measurableSpace_le_predictable_of_measurableSet
    (fun A h => (measurableSet_singleton _).prod (F.le _ A h))
    (fun i A h => measurableSet_Ioi.prod (F.le i A h))

theorem solution_meas (α β : ℝ) (N : Kernel Ω (Raw d)) : Measurable (solution α β N) := by
  have hm := (measurable_predictableSolution α β N).mono
    (MeasurableSpace.prod_mono (pred_product _) le_rfl) le_rfl
  exact hm.comp (((show Measurable (fun t : LevyIntegration.ST d × Ω => t.1.1.toNNReal) by fun_prop).prodMk
    measurable_snd).prodMk ((WithLp.measurable_ofLp 2 _).comp measurable_fst.snd))

variable [IsProbabilityMeasure P] [IsSFiniteKernel N]
  (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hb : α < 2)

theorem solution_pred [P.IsComplete] (β : ℝ) :
    (basis hN ha hb).Predictable (solution α β N) := by
  refine ⟨solution_meas α β N,?_⟩
  have hm := (measurable_predictableSolution α β N).mono
    (MeasurableSpace.prod_mono (pred_le (raw_le_past N P)) le_rfl) le_rfl
  rw [← BorelSpace.measurable_eq]
  simp only [solution,Real.toNNReal_coe]
  let : MeasurableSpace (ℝ≥0 × Ω) := (past N P).predictable
  exact hm.comp (measurable_fst.prodMk ((WithLp.measurable_ofLp 2 _).comp measurable_snd))

theorem integrand_pred [P.IsComplete] (β : ℝ) (q : SpaceTime d) :
    (basis hN ha hb).Predictable (integrand α β N q) := by
  have hd := (basis hN ha hb).deterministic_predictable (heat_meas β q)
  have hs := solution_pred hN ha hb β
  exact ⟨hd.measurable.mul hs.measurable,hd.predictable.mul hs.predictable⟩

theorem supported_mild (α β a : ℝ) (q : SpaceTime d) : supported (Gmild α β a q) := by
  intro z hz m
  have hn : ¬0 < z.1 := fun hp => hz ⟨hp,mem_univ _⟩
  simp [Gmild,linkR,link,hn]

omit [IsSFiniteKernel N] in
include hN in
theorem mild_agrees (hβ : 0 ≤ β) (hl : 0 < a) (q : SpaceTime d) :
    ∀ᵐ ω ∂P, agrees N (raw (jump (integrand α β N q)) a) (Gmild α β a q) ω := by
  filter_upwards [ae_predictableSolution_eq_uStar (β:=β) hN] with ω hw
  intro z
  change (if a < z.2.2 then
    ((if z.1 ∈ Ioo 0 q.1 then β * (heat (q.1-z.1) q.2 z.2.1).toReal else 0) *
      predictableSolution α β N (z.1.toNNReal,ω) z.2.1) * z.2.2 else 0) = _
  rw [Gmild,linkR,link,weightTop]
  by_cases hs : z.1 ∈ Ioo 0 q.1
  · rw [ite_eq_left hs,ite_eq_left (show 0 < z.1 ∧ z.1 < q.1 from hs),hw,
      Real.coe_toNNReal _ hs.1.le]
    by_cases hz : a < z.2.2
    · rw [ite_eq_left hz,indicator_of_mem (show z.2.2 ∈ Ioi a from hz),ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg hβ (hl.trans hz).le)]
      ring
    · simp [hz]
  · simp [hs, show ¬(0 < z.1 ∧ z.1 < q.1) from hs]

end NonlinearEW.Transport
