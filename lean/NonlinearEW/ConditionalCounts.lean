import StablePAM.Solution.KernelIndependence
import StablePAM.Solution.UsualPredictable
import PoissonRM.Uniqueness
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# From Mecke's identity to the future count law

Completing the past and taking right limits need care when a future set
has no gap after the observation time. We first separate the two time
regions, then recover every future count by a monotone limit.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ]

omit [IsSFiniteKernel N] [SigmaFinite μ] in
theorem counts (hN : SatisfiesMecke N P μ) {n : ℕ} {D : Fin n → Set (Atom X)}
    (hm : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Disjoint on D))
    (hf : ∀ i, μ (D i) ≠ ∞) (k : Fin n → ℕ) :
    P {ω | ∀ i, N ω (D i) = (k i : ℝ≥0∞)} =
      ∏ i, poissonMeasure (μ (D i)).toNNReal {k i} := by
  have he : {ω | ∀ i, N ω (D i) = (k i : ℝ≥0∞)} =
      {ω | cnt D (N ω) = val k} := by
    ext ω
    simp only [mem_ofPred_eq, funext_iff, cnt, val]
  rw [he, measure_count_eq hN hm hd hf k, measure_iUnion hd hm,tsum_fintype,
    ENNReal.toReal_sum (fun i _ => hf i), ← Finset.sum_neg_distrib,
    Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    pw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hpos : (0:ℝ) < (k i).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [poissonMeasure_singleton, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (hf i),
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf i),
    ENNReal.ofReal_natCast, div_eq_mul_inv,mul_assoc]

def past (N : Kernel Ω (Atom X)) (P : Measure Ω) :=
  usualAugmentation (positiveNoiseFiltration N) P

private def after (r : ℝ≥0) : Set (Atom X) := {z | (r:ℝ) < z.1}

private theorem after_meas (r : ℝ≥0) : MeasurableSet (after (X:=X) r) :=
  measurableSet_lt measurable_const measurable_fst

@[instance_reducible] private def later (N : Kernel Ω (Atom X)) (r : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (N ω).restrict (after r)) inferInstance

omit [IsSFiniteKernel N] in
private theorem later_mono : Antitone (later N) := by
  intro r u h
  have hs : after (X:=X) u ⊆ after r :=
    fun _ hz => lt_of_le_of_lt (show (r:ℝ) ≤ u from h) hz
  have he : (fun ω => (N ω).restrict (after u)) =
      (fun m : Measure (Atom X) => m.restrict (after u)) ∘
      (fun ω => (N ω).restrict (after r)) :=
    funext fun _ => (Measure.restrict_restrict_of_subset hs).symm
  unfold later
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_restrict_measure (after_meas u)).comap_le

omit [IsSFiniteKernel N] in
private theorem later_le (r : ℝ≥0) : later N r ≤ mΩ :=
  ((measurable_restrict_measure (after_meas r)).comp N.measurable).comap_le

private theorem indep_gap (hN : SatisfiesMecke N P μ) {s r : ℝ≥0} (hs : s < r) :
    Indep (later N r) (past N P s) P := by
  have hraw : Indep (positiveNoiseFiltration N r) (later N r) P := by
    let A : Set (Atom X) := {z | 0 < z.1 ∧ z.1 ≤ (r:ℝ)}
    have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
    have hd : Disjoint A (after r) :=
      disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h'
    exact indepFun_restrict_config hN hA (after_meas r) hd
  apply Indep.symm
  rw [indep_iff_forall_indepSet]
  intro A B hA hB
  obtain ⟨C,hC,he⟩ := exists_raw_at_later (F:=positiveNoiseFiltration N) (P:=P) hs hA
  have he' : A =ᵐ[P] C := he
  have hi : A ∩ B =ᵐ[P] C ∩ B := he.mono fun _ h => and_congr h Iff.rfl
  apply (indepSet_iff_measure_inter_eq_mul ((past N P).le s _ hA) (later_le (N:=N) r _ hB) P).mpr
  rw [measure_congr he',measure_congr hi]
  exact (hraw.indepSet_of_measurableSet hC hB).measure_inter_eq_mul

private def gaps (s : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨s + 1/((n:ℝ)+1), by positivity⟩

private theorem gap_pos (s : ℝ≥0) (n : ℕ) : s < gaps s n :=
  show (s:ℝ) < s + 1/((n:ℝ)+1) by exact lt_add_of_pos_right _ (by positivity)

private theorem gap_anti (s : ℝ≥0) : Antitone (gaps s) := by
  intro i j h
  change (s:ℝ) + 1/((j:ℝ)+1) ≤ (s:ℝ) + 1/((i:ℝ)+1)
  gcongr

omit [IsSFiniteKernel N] in
private theorem later_count {s : ℝ≥0} {B : Set (Atom X)} (hb : MeasurableSet B)
    (hs : ∀ z ∈ B, (s:ℝ) < z.1) :
    Measurable[⨆ n, later N (gaps s n)] (fun ω => N ω B) := by
  let D := fun n => B ∩ after (gaps s n)
  have hD : Monotone D := fun i j hij _ hz =>
    ⟨hz.1,lt_of_le_of_lt (show (gaps s j:ℝ) ≤ gaps s i from gap_anti s hij) hz.2⟩
  have hU : (⋃ n, D n) = B := by
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact hn.1
    · have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (s:ℝ)
      rw [add_zero] at ht
      obtain ⟨n,hn⟩ := (ht.eventually_lt_const (hs z h)).exists
      exact mem_iUnion.mpr ⟨n,h,hn⟩
  have he : (fun ω => N ω B) = fun ω => ⨆ n, ((N ω).restrict (after (gaps s n))) B := by
    funext ω
    simpa only [hU,Measure.restrict_apply hb,D] using (hD.measure_iUnion (μ:=N ω))
  rw [he]
  apply Measurable.iSup
  intro n
  exact ((Measure.measurable_coe hb).comp
    (comap_measurable (fun ω => (N ω).restrict (after (gaps s n))))).mono
      (le_iSup (fun k => later N (gaps s k)) n) le_rfl

theorem future_counts (hN : SatisfiesMecke N P μ) (s : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[past N P s] A) {n : ℕ} {D : Fin n → Set (Atom X)}
    (hm : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Disjoint on D))
    (hs : ∀ i, ∀ z ∈ D i, (s:ℝ) < z.1)
    (hf : ∀ i, μ (D i) ≠ ∞) (k : Fin n → ℕ) :
    P (A ∩ {ω | ∀ i, N ω (D i) = (k i : ℝ≥0∞)}) =
      P A * ∏ i, poissonMeasure (μ (D i)).toNNReal {k i} := by
  have hi : Indep (⨆ j, later N (gaps s j)) (past N P s) P :=
    indep_iSup_of_monotone (fun j => indep_gap hN (gap_pos s j)) (fun _ => later_le _)
      ((past N P).le s) (later_mono.comp (gap_anti s))
  have hb : MeasurableSet[⨆ j, later N (gaps s j)] {ω | ∀ i, N ω (D i) = (k i : ℝ≥0∞)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun i =>
      (later_count (N:=N) (hm i) (hs i)) (measurableSet_singleton _))
  rw [(hi.symm.indepSet_of_measurableSet hA hb).measure_inter_eq_mul, counts hN hm hd hf k]

end NonlinearEW.Transport
