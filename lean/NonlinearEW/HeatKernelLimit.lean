import NonlinearEW.Heat
import NonlinearEW.GaussianLimit

/-! A concrete space-time kernel for a spatially tested, linearized observable. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
variable {d : ℕ}

/-- A bounded initial profile, a spatial test, and the response at the terminal time.
For a smooth observable f, choose response = deriv f. -/
structure Observation (d : ℕ) where
  time : ℝ
  pos : 0 < time
  initial : Space d → ℝ
  test : Space d → ℝ
  response : ℝ → ℝ
  C : ℝ
  nn : 0 ≤ C
  initMeas : Measurable initial
  testMeas : Measurable test
  testInt : Integrable test
  respMeas : Measurable response
  initBdd : ∀ x, ‖initial x‖ ≤ C
  testBdd : ∀ x, ‖test x‖ ≤ C
  respBdd : ∀ z, ‖response z‖ ≤ C

namespace Observation
variable (o : Observation d)

def terminal (x : Space d) : ℝ :=
  o.test x * o.response (evolve o.initial o.time x)

theorem resp_meas :
    Measurable (fun x => o.response (evolve o.initial o.time x)) := by
  have h := (measurable_evolve o.initMeas).comp
    (show Measurable (fun x : Space d => (o.time,x)) by fun_prop)
  exact o.respMeas.comp h

theorem terminal_meas : Measurable o.terminal := o.testMeas.mul o.resp_meas

theorem terminal_int : Integrable o.terminal :=
  o.testInt.mul_bdd o.resp_meas.aestronglyMeasurable (ae_of_all _ fun _ => o.respBdd _)

theorem terminal_bdd (x : Space d) : ‖o.terminal x‖ ≤ o.C * o.C := by
  rw [terminal, norm_mul]
  exact mul_le_mul (o.testBdd _) (o.respBdd _) (norm_nonneg _) o.nn

def kernel (q : SpaceTime d) : ℝ :=
  if q.1 ∈ Ioo 0 o.time then
    evolve o.initial q.1 q.2 * evolve o.terminal (o.time-q.1) q.2
  else 0

theorem kernel_meas : Measurable o.kernel := by
  have h (t : ℝ) : Measurable (fun p : SpaceTime d => (t-p.1,p.2)) := by fun_prop
  have hm := (measurable_evolve o.terminal_meas).comp (h o.time)
  simp only [Function.comp_def] at hm
  unfold kernel
  exact Measurable.ite (measurable_fst measurableSet_Ioo)
    ((measurable_evolve o.initMeas).mul hm) measurable_const

theorem kernel_bdd (q : SpaceTime d) : ‖o.kernel q‖ ≤ o.C * (o.C * o.C) := by
  unfold kernel
  split_ifs with h
  · rw [norm_mul]
    exact mul_le_mul (evolve_bound o.initMeas o.initBdd h.1 _)
      (evolve_bound o.terminal_meas o.terminal_bdd (sub_pos.mpr h.2) _) (norm_nonneg _) o.nn
  · rw [norm_zero]
    exact mul_nonneg o.nn (mul_nonneg o.nn o.nn)

theorem kernel_slice {s : ℝ} (hs : s ∈ Ioo 0 o.time) :
    Integrable (fun x => o.kernel (s,x)) ∧
      (∫ x, ‖o.kernel (s,x)‖) ≤ o.C * (∫ x, ‖o.terminal x‖) := by
  have he : (fun x => o.kernel (s,x)) =
      (fun x => evolve o.initial s x * evolve o.terminal (o.time-s) x) :=
    funext fun x => ite_eq_left hs
  have hv := evolve_contraction o.terminal_meas o.terminal_int (sub_pos.mpr hs.2)
  have hm := (measurable_evolve o.initMeas).comp
    (show Measurable (fun x : Space d => (s,x)) by fun_prop)
  simp only [Function.comp_def] at hm
  have hb := evolve_bound o.initMeas o.initBdd hs.1
  have hi := hv.1.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [he]
  refine ⟨hi, ?_⟩
  simp only [fun x => congrFun he x]
  calc
    _ ≤ ∫ x, o.C * ‖evolve o.terminal (o.time-s) x‖ := by
      refine integral_mono hi.norm (hv.1.norm.const_mul _) (fun x => ?_)
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hv.2 o.nn

theorem kernel_int : Integrable o.kernel := by
  let A := Ioo (0:ℝ) o.time
  have he {s : ℝ} (hs : s ∉ A) : (fun x => o.kernel (s,x)) = (fun _ => 0) :=
    funext fun x => ite_eq_right hs
  change Integrable o.kernel ((volume : Measure ℝ).prod volume)
  rw [integrable_prod_iff o.kernel_meas.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun s => ?_
    by_cases hs : s ∈ A
    · exact (o.kernel_slice hs).1
    · rw [he hs]
      exact integrable_zero _ _ _
  · let M := o.C * ∫ x, ‖o.terminal x‖
    have hm : MeasurableSet A := measurableSet_Ioo
    have hc : Integrable (A.indicator (fun _ => M)) (volume : Measure ℝ) :=
      (integrable_indicator_iff hm).mpr (integrableOn_const (by simp [A]))
    refine hc.mono' (o.kernel_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs]; exact (o.kernel_slice hs).2
    · rw [indicator_of_notMem hs]
      have ez (x : Space d) : o.kernel (s,x) = 0 := congrFun (he hs) x
      simp [ez]

/-- The manuscript's deterministic kernel belongs to L¹ and L². -/
def asTest : Test d where
  val := o.kernel
  meas := o.kernel_meas
  int := o.kernel_int
  sq := by
    simp only [sq]
    exact o.kernel_int.mul_bdd o.kernel_meas.aestronglyMeasurable (ae_of_all _ o.kernel_bdd)

theorem gaussian_heat_limit {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) :
    ∃ X : (n : ℕ) → Ω n → ℝ,
      (∀ n, IsIntegral o.asTest (α n) (N n) (P n) (X n)) ∧
      TendstoInDistribution X atTop id P (gaussianReal 0 o.asTest.variance) :=
  exists_integrals_gaussian_limit o.asTest hN ha hb h

end Observation
end NonlinearEW
