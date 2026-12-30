import NonlinearEW.PositiveNormalRate
import NonlinearEW.Flat

/-!
# A bounded integrable family of endpoint factors

The common horizon can be longer than any observation time. Extending
each factor by zero keeps both its total energy and its cross products.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal

variable {V : ℝ} {ι : Type*} [Fintype ι]

structure Endpoint (t : ℝ) (B : ℝ × Plane → ℝ) (H V : ℝ) : Prop where
  meas : Measurable B
  support : ∀ q : ℝ × Plane, q.1 ∉ Set.Ioo 0 t → B q = 0
  size : ∀ q, ‖B q‖ ≤ H
  int : ∀ s, Integrable (fun y => B (s,y))
  mass : ∀ s, (∫ y, ‖B (s,y)‖) ≤ V

theorem Endpoint.sup_nn (e : Endpoint t B H V) : 0 ≤ H :=
  (norm_nonneg _).trans (e.size 0)

theorem Endpoint.mass_nn (e : Endpoint t B H V) : 0 ≤ V :=
  (integral_nonneg (fun _ => norm_nonneg _)).trans (e.mass 0)

theorem Endpoint.control (e : Endpoint t B H V) : Control t B H (H*V) := by
  refine ⟨e.meas,e.sup_nn,mul_nonneg e.sup_nn e.mass_nn,
    fun q _ => by simpa only [Real.norm_eq_abs] using e.size q,?_⟩
  intro s _
  have hm : Measurable fun y => ‖B (s,y)‖ₑ :=
    (e.meas.comp (measurable_const.prodMk measurable_id)).eNorm
  have hn := ofReal_integral_eq_lintegral_ofReal (e.int s).norm
    (ae_of_all _ (fun _ => norm_nonneg _))
  simp only [ofReal_norm] at hn
  rw [ENNReal.ofReal_mul e.sup_nn]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal (e.mass s)) _)
  rw [hn,← lintegral_const_mul _ hm]
  exact lintegral_mono fun y => by
    rw [sq]
    exact mul_le_mul_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (e.size (s,y))) _

theorem Endpoint.area (e : Endpoint t B H V) :
    Positive.area B 0 t = ∫ q, B q ^ 2 := by
  rw [Positive.area,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) (e.meas.pow_const _).aestronglyMeasurable]
  refine congrArg ENNReal.toReal ?_
  have he : ∀ q, ENNReal.ofReal (B q ^ 2) = ‖B q‖ₑ ^ 2 := fun q => by
    rw [← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]
  simp_rw [he]
  rw [Measure.volume_eq_prod,lintegral_prod _ (e.meas.eNorm.pow_const _).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Ioo 0 t
  · rw [indicator_of_mem hs]
    rfl
  rw [indicator_of_notMem hs]
  simp [fun y => e.support (s,y) hs]

def assembly (B : ι → ℝ × Plane → ℝ) (c : ι → ℝ) (q : ℝ × Plane) := ∑ i, c i * B i q

def combinedBound (H c : ι → ℝ) := ∑ i, |c i| * H i

theorem Endpoint.combine {B : ι → ℝ × Plane → ℝ} {H V : ι → ℝ}
    (e : ∀ i, Endpoint t (B i) (H i) (V i)) (c : ι → ℝ) :
    Endpoint t (assembly B c) (combinedBound H c) (combinedBound V c) := by
  have hi (s : ℝ) (i : ι) : Integrable (fun y => c i * B i (s,y)) :=
    ((e i).int s).const_mul _
  have hsum (s : ℝ) : Integrable (fun y => assembly B c (s,y)) :=
    integrable_finsetSum _ fun i _ => hi s i
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (e i).meas.const_mul _),?_,?_,hsum,?_⟩
  · exact fun q hq => sum_eq_zero fun i _ => by rw [(e i).support q hq,mul_zero]
  · intro q
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((e i).size q) (abs_nonneg _)
  · intro s
    refine (integral_mono (hsum s).norm (integrable_finsetSum _ fun i _ => (hi s i).norm)
      (fun _ => norm_sum_le _ _)).trans ?_
    rw [integral_finsetSum _ (fun i _ => (hi s i).norm)]
    exact sum_le_sum fun i _ => by
      simp only [norm_mul,integral_const_mul,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [Real.norm_eq_abs] using (e i).mass s

def probeMass (D : Flat.Probe) := ∫ x, ‖D.h x‖

theorem probe_endpoint (D : Flat.Probe) (ht : D.t ≤ t) :
    Endpoint t D.phi D.bound (probeMass D) := by
  have hH := (norm_nonneg _).trans (D.bounded 0)
  have hm : 0 ≤ probeMass D := integral_nonneg fun _ => norm_nonneg _
  refine ⟨D.kernel ▸ D.data.o.asTest.meas,?_,?_,?_,?_⟩
  · intro q hq
    rw [Flat.Probe.phi,ite_eq_right (fun h => hq (Set.Ioo_subset_Ioo_right ht h))]
  · intro q
    rw [Flat.Probe.phi]
    split_ifs with h
    · exact evolve_bound D.measurable D.bounded (sub_pos.mpr h.2) _
    · simpa using hH
  · intro s
    by_cases h : s ∈ Set.Ioo 0 D.t
    · simpa only [Flat.Probe.phi,h,ite_true] using
        (evolve_contraction D.measurable D.integrable (sub_pos.mpr h.2)).1
    · simp [Flat.Probe.phi,h]
  · intro s
    by_cases h : s ∈ Set.Ioo 0 D.t
    · simpa only [Flat.Probe.phi,h,ite_true,probeMass] using
        (evolve_contraction D.measurable D.integrable (sub_pos.mpr h.2)).2
    · simpa [Flat.Probe.phi,h] using hm

end NonlinearEW.Positive
