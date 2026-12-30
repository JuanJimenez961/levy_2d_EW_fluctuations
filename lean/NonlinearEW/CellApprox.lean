import NonlinearEW.CellPartition

/-!
# Approximation of every cell sum in a common refinement
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

open Prekopa
namespace Partition
variable {η : ℝ≥0∞} {p : Partition η}

lemma Refines.raw_sum (h : p.Refines D) (w : ℝ → ℝ≥0∞) (m : Config) :
    raw w D m = ∑ i ∈ p.parts D, raw w (p.B i) m := by
  have hd : (↑(p.parts D) : Set (Fin p.n)).PairwiseDisjoint (fun i => zone (p.B i)) :=
    fun _ _ _ _ hij => (p.disj hij).preimage loc
  have he : zone D = ⋃ i ∈ p.parts D, zone (p.B i) := by
    simpa only [zone,preimage_iUnion] using congrArg (preimage loc) (show D = _ from h)
  unfold raw
  rw [he,lintegral_biUnion_finset hd (fun i _ => zone_meas (p.meas i))]

lemma Refines.vol_sum (h : p.Refines D) : volume D = ∑ i ∈ p.parts D, volume (p.B i) :=
  (congrArg volume (show D = _ from h)).trans (measure_biUnion_finset
    (fun _ _ _ _ he => p.disj he) (fun i _ => p.meas i))

def approx (α β δ : ℝ) (p : Partition η) (D : Set Base) (y : Fin p.n → ℝ≥0∞) :=
  ∑ i ∈ p.parts D, evalMark α β δ (y i)

lemma approx_meas : Measurable (approx α β δ p D) := by unfold approx; fun_prop

lemma approx_geom (ha : 0 < α) (hb : 0 ≤ β) (δ : ℝ) :
    Geometric (approx α β δ p D ∘ randomize α p.B) :=
  Geometric.sum (p.parts D) (fun i _ => geometric_mark ha hb
    (show 0 ≤ volume.real (p.B i) from measureReal_nonneg) δ i)

def peaks (p : Partition η) (m : Config) (i : Fin p.n) := largest (p.B i) m
@[fun_prop] lemma peaks_meas (p : Partition η) : Measurable p.peaks :=
  Measurable.of_eval fun i => largest_meas (p.meas i)

omit [IsSFiniteKernel N] in
theorem L1_approx (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hb : 0 ≤ β)
    (hδ : 0 < δ) {k : ℕ} {p : Partition (mesh α k)} (h : p.Refines D) :
    (∫⁻ ω, ‖approx α β δ p D (p.peaks (N ω)) - (raw (softWeight α β δ) D (N ω)).toReal‖ₑ ∂P)
      ≤ volume D * error α β δ k := by
  let w := softWeight α β δ
  let A := fun i ω => retained α β δ (p.B i) (N ω)
  let F := fun i ω => raw w (p.B i) (N ω)
  have hp (i : Fin p.n) : volume (p.B i) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (p.small i)
  have hd (i : Fin p.n) : ∀ᵐ ω ∂P, A i ω ≤ F i ω ∧ F i ω ≠ ∞ :=
    (retained_le_raw hN (zero_lt_one.trans ha) hb hδ.le (p.meas i) (hp i)).and
      (finite_raw hN (softWeight_meas _ _ _) (softWeight_finite ha hb hδ) (p.meas i) (hp i))
  have hi (i : Fin p.n) : Measurable (fun ω => F i ω - A i ω) :=
    ((raw_meas (softWeight_meas _ _ _) (p.meas i)).comp N.measurable).sub
      ((retained_meas (p.meas i) _ _ _).comp N.measurable)
  calc
    _ ≤ ∫⁻ ω, ∑ i ∈ p.parts D, (F i ω - A i ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_all_iff.mpr hd] with ω hω
      have hrep : approx α β δ p D (p.peaks (N ω)) =
          ∑ i ∈ p.parts D, (A i ω).toReal :=
        Finset.sum_congr rfl fun i _ => (retained_real hb α δ (p.B i) _).symm
      rw [hrep, h.raw_sum, ENNReal.toReal_sum (fun i _ => (hω i).2)]
      rw [← Finset.sum_sub_distrib]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hr := ENNReal.toReal_mono (hω i).2 (hω i).1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hω i).2, ENNReal.ofReal_toReal (retained_finite _ _ _ _ _)]
    _ ≤ _ := by
      rw [lintegral_finsetSum _ (fun i _ => hi i),h.vol_sum,Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => cell_bound hN ha hb hδ (p.meas i) (p.small i)

omit [IsSFiniteKernel N] in
theorem convergence (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hb : 0 ≤ β)
    (hδ : 0 < δ) (hd : MeasurableSet D) (hf : volume D ≠ ∞)
    (p : ∀ k, Partition (mesh α k)) (h : ∀ k, (p k).Refines D) :
    TendstoInMeasure P (fun k ω => approx α β δ (p k) D ((p k).peaks (N ω))) atTop
      (fun ω => (raw (softWeight α β δ) D (N ω)).toReal) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  have he := ENNReal.Tendsto.const_mul (error_limit ha hb hδ) (.inr hf)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => bot_le) (fun k => ?_)
  have hm := ((approx_meas (p:=p k) (D:=D) (α:=α) (β:=β) (δ:=δ)).comp
    ((peaks_meas _).comp N.measurable)).sub
      ((raw_meas (softWeight_meas α β δ) hd).ennreal_toReal.comp N.measurable)
  exact (eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable).le.trans
    (L1_approx hN ha hb hδ (h k))

end Partition
end NonlinearEW.Cells
