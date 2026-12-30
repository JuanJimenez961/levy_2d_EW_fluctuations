import NonlinearEW.ConditionalCounts
import NonlinearEW.LevyMoment
import StablePAM.Solution.Model
import StablePAM.Solution.FieldConvolution

/-!
# The stable Poisson measure as a Lévy basis

StablePAM uses (time,(coordinates,mark)) on the entire time axis.
LevyIntegration uses ((time,Euclidean coordinates),mark) at positive times.
We restrict exactly once. No random measure is resampled.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {d : ℕ} {α : ℝ}

abbrev Raw (d : ℕ) := Atom (Fin d → ℝ)
abbrev Pos (d : ℕ) := LevyIntegration.Mark d

def positive (d : ℕ) : Set (Raw d) :=
  Ioi (0:ℝ) ×ˢ univ

theorem positive_meas (d : ℕ) : MeasurableSet (positive d) :=
  measurableSet_Ioi.prod MeasurableSet.univ

def pack (d : ℕ) : Raw d ≃ᵐ Pos d :=
  MeasurableEquiv.prodAssoc.symm.trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ))).prodCongr
      (MeasurableEquiv.refl ℝ))

theorem pack_time (v : Raw d) : (pack d v).1.1 = v.1 := rfl

theorem pack_preserving (d : ℕ) (α : ℝ) :
    MeasurePreserving (pack d) ((intensity d α).restrict (positive d))
      ((LevyIntegration.base d).prod (levyMeasure α)) := by
  rw [intensity,positive,← Measure.restrict_prod_eq_prod_univ]
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  have h := (measurePreserving_prodAssoc V (volume : Measure (Fin d → ℝ)) (levyMeasure α)).symm
  exact (((MeasurePreserving.id V).prod (PiLp.volume_preserving_toLp (Fin d))).prod
    (MeasurePreserving.id (levyMeasure α))).comp h

theorem positive_marks (α : ℝ) : ∀ᵐ z ∂levyMeasure α, 0 < z :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem jump_condition (ha : 1 < α) (hb : α < 2) :
    LevyIntegration.jumpMoment (levyMeasure α) 2 1 ≠ ∞ := by
  have hl := lintegral_weight_rpow_le (a:=0) (b:=1)
    (zero_lt_one.trans ha).le zero_le_one le_rfl hb
  have hh := lintegral_weightTop ha zero_le_one zero_lt_one
  have hf := ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl,
    hh.trans_ne ENNReal.ofReal_ne_top⟩
  refine ne_top_of_le_ne_top hf ?_
  rw [← lintegral_add_left ((measurable_weight 1 0 1).pow_const (2:ℝ))]
  apply lintegral_mono_ae
  filter_upwards [positive_marks α] with z hz
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hz]
  rcases le_or_gt z 1 with h|h
  · have hz' : z ∈ Ioc (0:ℝ) 1 := ⟨hz,h⟩
    rw [weight, indicator_of_mem hz', one_mul]
    exact (ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      le_self_add
  · rw [weightTop, indicator_of_mem (show z ∈ Ioi (1:ℝ) from h), one_mul]
    refine (ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [ENNReal.one_rpow]
    exact (show (1:ℝ≥0∞) ≤ ENNReal.ofReal z by
      simpa using ENNReal.ofReal_le_ofReal h.le).trans le_add_self

theorem big_drift (ha : 1 < α) :
    (∫ z in Ioi (1:ℝ), z ∂levyMeasure α) = α / (α - 1) := by
  rw [integral_eq_lintegral_of_nonneg_ae (f:=fun z : ℝ => z) (μ:=(levyMeasure α).restrict (Ioi 1))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun z hz => zero_le_one.trans (le_of_lt hz)))
    measurable_id.aestronglyMeasurable]
  have h := lintegral_weightTop ha zero_le_one zero_lt_one
  simp only [weightTop,one_mul, lintegral_indicator measurableSet_Ioi] at h
  rw [h, ENNReal.toReal_ofReal (massTop_nonneg ha zero_le_one zero_lt_one)]
  simp [massTop]

theorem complete_past (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (s : ℝ≥0) :
    completedAt P (F s) ≤ usualAugmentation F P s := by
  let C : Filtration ℝ≥0 mΩ := ⟨fun i => completedAt P (F i),
    fun _ _ hij _ ⟨hA,B,hB,he⟩ => ⟨hA,B,F.mono hij _ hB,he⟩,fun _ _ h => h.1⟩
  exact C.le_rightCont s

theorem raw_le_past {X : Type*} [MeasurableSpace X] (N : Kernel Ω (Atom X)) (P : Measure Ω) :
    positiveNoiseFiltration N ≤ past N P := by
  intro s A hA
  exact complete_past (positiveNoiseFiltration N) P s A
    ⟨(positiveNoiseFiltration N).le s _ hA,A,hA,Eventually.of_forall fun _ => Iff.rfl⟩

theorem past_complete {X : Type*} [MeasurableSpace X] (N : Kernel Ω (Atom X)) (P : Measure Ω)
    [P.IsComplete] : (past N P).IsComplete P := by
  constructor
  intro A hA s
  refine complete_past (positiveNoiseFiltration N) P s A
    ⟨Measure.IsComplete.out' _ hA,∅,@MeasurableSet.empty _ (positiveNoiseFiltration N s),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hA] with ω hω
  simp [hω]

def configuration (N : Kernel Ω (Raw d)) (ω : Ω) :=
  ((N ω).restrict (positive d)).map (pack d)

theorem config_count (N : Kernel Ω (Raw d)) (B : Set (Pos d)) (hb : MeasurableSet B)
    (ω : Ω) :
    configuration N ω B = N ω ((pack d ⁻¹' B) ∩ positive d) := by
  rw [configuration,Measure.map_apply (pack d).measurable hb,
    Measure.restrict_apply (hb.preimage (pack d).measurable)]

theorem config_adapted (N : Kernel Ω (Raw d)) (P : Measure Ω) (s : ℝ≥0)
    (B : Set (Pos d)) (hb : MeasurableSet B) (hs : ∀ z ∈ B, z.1.1 ≤ (s:ℝ)) :
    Measurable[past N P s] (fun ω => configuration N ω B) := by
  let A := (pack d ⁻¹' B) ∩ positive d
  have ha : MeasurableSet A := (hb.preimage (pack d).measurable).inter (positive_meas d)
  let E : Set (Raw d) := {z | 0 < z.1 ∧ z.1 ≤ (s:ℝ)}
  have h : A ⊆ E := fun z hz => ⟨hz.2.1,hs (pack d z) hz.1⟩
  have he : (fun ω => configuration N ω B) = (fun ω => ((N ω).restrict E) A) := by
    funext ω
    rw [config_count N B hb,Measure.restrict_apply ha,inter_eq_left.mpr h]
  rw [he]
  have hm : Measurable[positiveNoiseFiltration N s] (fun ω => ((N ω).restrict E) A) :=
    (Measure.measurable_coe ha).comp (comap_measurable (fun ω => (N ω).restrict E))
  exact hm.mono (raw_le_past N P s) le_rfl

variable {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] [IsProbabilityMeasure P]

theorem config_future (hN : SatisfiesMecke N P (intensity d α))
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[past N P s] A)
    (n : ℕ) (B : Fin n → Set (Pos d)) (hb : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, ∀ z ∈ B i, (s:ℝ) < z.1.1)
    (hf : ∀ i, ((LevyIntegration.base d).prod (levyMeasure α)) (B i) ≠ ∞)
    (k : Fin n → ℕ) :
    P (A ∩ {ω | ∀ i, configuration N ω (B i) = (k i : ℝ≥0∞)}) =
      P A * ∏ i, poissonMeasure (((LevyIntegration.base d).prod (levyMeasure α)) (B i)).toNNReal {k i} := by
  let D := fun i => (pack d ⁻¹' B i) ∩ positive d
  have hm (i) : MeasurableSet (D i) :=
    ((hb i).preimage (pack d).measurable).inter (positive_meas d)
  have hμ (i) : intensity d α (D i) =
      (LevyIntegration.base d).prod (levyMeasure α) (B i) := by
    have he := (pack_preserving d α).measure_preimage (hb i).nullMeasurableSet
    rw [Measure.restrict_apply ((hb i).preimage (pack d).measurable)] at he
    exact he
  have hd' : Pairwise (Disjoint on D) := by
    intro i j hij
    exact disjoint_left.mpr fun z h h' => disjoint_left.mp (hd hij)
      (show pack d z ∈ B i from h.1) h'.1
  have hs' : ∀ i, ∀ z ∈ D i, (s:ℝ) < z.1 := fun i z hz => hs i (pack d z) hz.1
  have hh := future_counts hN s hA hm hd' hs' (fun i => (hμ i).trans_ne (hf i)) k
  simp_rw [hμ] at hh
  simp_rw [fun i => config_count N (B i) (hb i)]
  exact hh

/-- The Lévy triplet uses χ(z) = z on |z| ≤ 1 and zero elsewhere.
The negative drift compensates the remaining positive marks. -/
def basis [P.IsComplete] (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hb : α < 2) : LevyIntegration.Noise d P where
  isProbability := inferInstance
  ν := levyMeasure α
  b := -(α / (α - 1))
  sigmaFinite := inferInstance
  noZero := measure_eq_zero_iff_ae_notMem.mpr
    ((positive_marks α).mono fun _ h => ne_of_gt h)
  levy := jump_condition ha hb
  F := past N P
  complete := past_complete N P
  rightContinuous := by unfold past usualAugmentation; dsimp only; infer_instance
  N := configuration N
  measurable := (Measure.measurable_map _ (pack d).measurable).comp
    ((measurable_restrict_measure (positive_meas d)).comp N.measurable)
  positiveTimes := by
    apply ae_of_all
    intro ω
    rw [config_count N _ (measurableSet_le measurable_fst.fst measurable_const)]
    convert measure_empty (μ:=N ω) using 2
    exact eq_empty_of_forall_notMem (fun z hz =>
      (not_lt.mpr (show z.1 ≤ 0 from hz.1)) hz.2.1)
  adapted := config_adapted N P
  future := config_future hN

theorem compensation [P.IsComplete] (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hb : α < 2) :
    (basis hN ha hb).b + ∫ z in Ioi (1:ℝ), z ∂(basis hN ha hb).ν = 0 := by
  change -(α / (α-1)) + (∫ z in Ioi (1:ℝ), z ∂levyMeasure α) = 0
  rw [big_drift ha, neg_add_cancel]


end NonlinearEW.Transport
