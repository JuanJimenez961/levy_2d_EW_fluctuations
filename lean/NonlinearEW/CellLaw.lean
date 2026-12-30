import NonlinearEW.ExponentialProduct
import NonlinearEW.CDFLimits

/-!
# Joint law of cell maxima and log-concavity

The product law is derived for the actual Poisson measure. A cell of zero
volume contributes the constant zero.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open Prekopa Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}


def frechet (α c x : ℝ) := ENNReal.ofReal ((c/x) ^ (α⁻¹))

@[fun_prop] lemma frechet_meas (α c : ℝ) : Measurable (frechet α c) := by
  unfold frechet
  fun_prop

lemma frechet_le (ha : 0 < α) (hc : 0 ≤ c) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    frechet α c x ≤ ENNReal.ofReal r ↔ c * r ^ (-α) ≤ x := by
  rw [frechet, ENNReal.ofReal_le_ofReal_iff hr.le,
    Real.rpow_inv_le_iff_of_pos (by positivity) hr.le ha, Real.rpow_neg hr.le,
    ← div_eq_mul_inv, div_le_iff₀ hx, div_le_iff₀ (by positivity : 0 < r ^ α), mul_comm]

theorem frechet_cdf (ha : 0 < α) (hc : 0 ≤ c) (hr : 0 < r) :
    unitExp.map (frechet α c) (Iic (ENNReal.ofReal r)) =
      ENNReal.ofReal (Real.exp (-(c * r ^ (-α)))) := by
  rw [Measure.map_apply (frechet_meas _ _) measurableSet_Iic]
  have he : frechet α c ⁻¹' Iic (ENNReal.ofReal r) =ᵐ[unitExp] Ici (c * r ^ (-α)) := by
    filter_upwards [unitExp_mem] with x hx
    exact frechet_le ha hc hr hx
  rw [measure_congr he]
  rcases eq_or_lt_of_le hc with h|h
  · rw [← h,zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one]
    refine (measure_congr (t := univ) ?_).trans measure_univ
    filter_upwards [unitExp_mem] with x hx
    exact iff_of_true hx.le (mem_univ _)
  · exact unitExp_Ici (by positivity)

private theorem cdf_unique {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ r : ℝ, 0 < r → μ (Iic (ENNReal.ofReal r)) = ν (Iic (ENNReal.ofReal r))) :
    μ = ν := by
  apply Measure.ext_of_Iic
  intro t
  by_cases ht : t = ∞
  · simp [ht]
  let R := fun n : ℕ => t.toReal + ((n:ℝ)+1)⁻¹
  let S := fun n : ℕ => Iic (ENNReal.ofReal (R n))
  have hm : Antitone S := by
    intro i j hij
    exact Iic_subset_Iic.mpr (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (inv_anti₀ (by positivity : 0 < (i:ℝ)+1) (by gcongr))))
  have hlim : Tendsto R atTop (𝓝 t.toReal) := by
    have hd : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [add_zero] using! (tendsto_const_nhds (x:=t.toReal)).add hd.inv_tendsto_atTop
  have hs : ⋂ n, S n = Iic t := by
    ext x
    rw [mem_iInter,mem_Iic]
    constructor
    · intro h'
      simpa only [ENNReal.ofReal_toReal ht] using ge_of_tendsto
        (ENNReal.tendsto_ofReal hlim) (Eventually.of_forall h')
    · intro h' i
      exact h'.trans ((ENNReal.ofReal_toReal ht).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))))
  have hh (m : Measure ℝ≥0∞) [IsProbabilityMeasure m] :
      Tendsto (fun n => m (S n)) atTop (𝓝 (m (Iic t))) := by
    rw [← hs]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet) hm
      ⟨0,measure_ne_top _ _⟩
  apply tendsto_nhds_unique (hh μ)
  exact (hh ν).congr' (Eventually.of_forall fun n => (h _ (by unfold R; positivity)).symm)

omit [IsSFiniteKernel N] in
lemma largest_law (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α)
    (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    P.map (fun ω => largest D (N ω)) = unitExp.map (frechet α (volume.real D)) := by
  have h : Measurable (fun ω => largest D (N ω)) := (largest_meas hd).comp N.measurable
  have : IsProbabilityMeasure (P.map (fun ω => largest D (N ω))) :=
    ⟨by rw [Measure.map_apply h MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (unitExp.map (frechet α (volume.real D))) :=
    ⟨by rw [Measure.map_apply (frechet_meas _ _) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply cdf_unique
  intro r hr
  rw [Measure.map_apply h measurableSet_Iic, frechet_cdf ha measureReal_nonneg hr]
  exact largest_cdf hN ha hd hf hr

/-- The joint law of maxima, allowing null cells. -/
theorem joint_law {n : ℕ} (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α)
    {B : Fin n → Set Base} (hm : ∀ i, MeasurableSet (B i)) (hf : ∀ i, volume (B i) ≠ ∞)
    (hd : Pairwise (Disjoint on B)) :
    P.map (fun ω i => largest (B i) (N ω)) =
    (iidExp n).map (fun x i => frechet α (volume.real (B i)) (x i)) := by
  have hm' (i : Fin n) : AEMeasurable (fun ω => largest (B i) (N ω)) P :=
    ((largest_meas (hm i)).comp N.measurable).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm').mp (largest_independent hN hm hd),iidExp,
    Measure.pi_map_pi (f := fun i => frechet α (volume.real (B i)))
      (fun i => (frechet_meas _ _).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => largest_law hN ha (hm i) (hf i))

def randomize {n : ℕ} (α : ℝ) (B : Fin n → Set Base) (x : Vec n) (i : Fin n) :=
  frechet α (volume.real (B i)) (x i)

@[fun_prop] theorem randomize_meas {n : ℕ} (α : ℝ) (B : Fin n → Set Base) :
    Measurable (randomize α B) :=
  Measurable.of_eval fun i => (frechet_meas α (volume.real (B i))).comp (measurable_pi_apply i)

/-- Prékopa's inequality applied to an actual function of the maxima. -/
theorem mix_largest {n : ℕ} (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α)
    {B : Fin n → Set Base} (hm : ∀ i, MeasurableSet (B i)) (hf : ∀ i, volume (B i) ≠ ∞)
    (hd : Pairwise (Disjoint on B)) {T : (Fin n → ℝ≥0∞) → ℝ} (ht : Measurable T)
    (hc : ContinuousOn (T ∘ randomize α B) (orthant n))
    (hx : ConvexOn ℝ (orthant n) (T ∘ randomize α B)) :
    Mix P (fun ω => T (fun i => largest (B i) (N ω))) := by
  have hM : Measurable (fun ω i => largest (B i) (N ω)) :=
    Measurable.of_eval fun i => (largest_meas (hm i)).comp N.measurable
  have he (u : ℝ) : CDF P (fun ω => T (fun i => largest (B i) (N ω))) u =
      level (T ∘ randomize α B) u := by
    rw [← iidExp_real (ht.comp (randomize_meas α B))]
    have h := congrArg (fun m => m {v | T v ≤ u}) (joint_law hN ha hm hf hd)
    change P.map (fun ω i => largest (B i) (N ω)) {v | T v ≤ u} =
      (iidExp n).map (randomize α B) {v | T v ≤ u} at h
    rw [Measure.map_apply hM (measurableSet_le ht measurable_const),
      Measure.map_apply (randomize_meas α B) (measurableSet_le ht measurable_const)] at h
    exact congrArg ENNReal.toReal h
  intro p q hp hq hw u w
  rw [he,he,he]
  exact level_log_concave hc hx hp.le hq.le hw u w

omit [IsSFiniteKernel N] in
theorem largest_finite (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α)
    (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    ∀ᵐ ω ∂P, largest D (N ω) ≠ ∞ := by
  have h := largest_law hN ha hd hf
  have he : Measurable (fun ω => largest D (N ω)) := (largest_meas hd).comp N.measurable
  have hm : (P.map (fun ω => largest D (N ω))) {∞} = 0 := by
    rw [h,Measure.map_apply (frechet_meas _ _) (measurableSet_singleton _)]
    simp [preimage, frechet]
  rw [Measure.map_apply he (measurableSet_singleton _)] at hm
  exact measure_eq_zero_iff_ae_notMem.mp hm

end NonlinearEW.Cells
