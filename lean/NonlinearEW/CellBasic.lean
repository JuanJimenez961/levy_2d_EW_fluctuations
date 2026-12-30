import NonlinearEW.ConditionalCounts
import NonlinearEW.MildBridge
import StablePAM.Noise.DisjointNoise

/-!
# Poisson maxima in space-time cells

We keep the original positive marks and intensity α z^(-1-α) dz.
The cell volumes below are space-time Lebesgue measures.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

abbrev Base := SpaceTime 2
abbrev Point := Atom (Fin 2 → ℝ)
abbrev Config := Measure Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}


def loc (p : Point) : Base := (p.1,p.2.1)
@[fun_prop] lemma loc_meas : Measurable loc := measurable_fst.prodMk measurable_snd.fst

def zone (D : Set Base) : Set Point := loc ⁻¹' D
def high (D : Set Base) (r : ℝ) : Set Point := {p | loc p ∈ D ∧ r < p.2.2}

lemma zone_meas (hd : MeasurableSet D) : MeasurableSet (zone D) := loc_meas hd
lemma high_meas (hd : MeasurableSet D) (r : ℝ) : MeasurableSet (high D r) :=
  (zone_meas hd).inter (measurableSet_lt measurable_const measurable_snd.snd)

lemma high_intensity (ha : 0 < α) (hd : MeasurableSet D) (hr : 0 < r) :
    intensity 2 α (high D r) = volume D * ENNReal.ofReal (r ^ (-α)) := by
  have he : MeasurePreserving (⇑MeasurableEquiv.prodAssoc.symm)
      (intensity 2 α) ((volume : Measure Base).prod (levyMeasure α)) :=
    (measurePreserving_prodAssoc volume volume (levyMeasure α)).symm
  have h := he.measure_preimage (hd.prod (measurableSet_Ioi (a:=r))).nullMeasurableSet
  rw [Measure.prod_prod, levyMeasure_Ioi ha hr] at h
  exact h

lemma high_finite (ha : 0 < α) (hd : MeasurableSet D) (hf : volume D ≠ ∞) (hr : 0 < r) :
    intensity 2 α (high D r) ≠ ∞ := by
  rw [high_intensity ha hd hr]
  exact ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top

def peak (m : Config) : ℝ≥0∞ := essSup (fun p => ENNReal.ofReal p.2.2) m

lemma peak_le (m : Config) (a : ℝ≥0∞) :
    peak m ≤ a ↔ m {p | a < ENNReal.ofReal p.2.2} = 0 := by
  have h : (∀ᵐ p ∂m, ENNReal.ofReal p.2.2 ≤ a) ↔
      m {p | a < ENNReal.ofReal p.2.2} = 0 := by simp only [ae_iff, not_le]
  exact ⟨fun he => h.mp ((ae_le_essSup (μ := m) (f := fun p : Point => ENNReal.ofReal p.2.2)).mono fun _ hp => hp.trans he),
    fun he => essSup_le_of_ae_le a (h.mpr he)⟩

@[fun_prop] lemma peak_meas : Measurable peak := by
  apply measurable_of_Iic
  intro a
  have hm : MeasurableSet {p : Point | a < ENNReal.ofReal p.2.2} :=
    measurableSet_lt measurable_const measurable_snd.snd.ennreal_ofReal
  simp only [preimage, mem_Iic, peak_le]
  exact measurableSet_eq_fun (Measure.measurable_coe hm) measurable_const

def largest (D : Set Base) (m : Config) := peak (m.restrict (zone D))

@[fun_prop] lemma largest_meas (hd : MeasurableSet D) : Measurable (largest D) :=
  peak_meas.comp (measurable_restrict_measure (zone_meas hd))

lemma largest_le (m : Config) (D : Set Base) (hr : 0 ≤ r) :
    largest D m ≤ ENNReal.ofReal r ↔ m (high D r) = 0 := by
  rw [largest, peak_le, Measure.restrict_apply
    (measurableSet_lt measurable_const measurable_snd.snd.ennreal_ofReal)]
  have he : {p : Point | ENNReal.ofReal r < ENNReal.ofReal p.2.2} ∩ zone D =
      high D r := by
    ext p
    simp only [zone, mem_preimage, mem_inter_iff, high, mem_ofPred_eq, ← not_le,
      ENNReal.ofReal_le_ofReal_iff hr, and_comm]
  rw [he]

omit [IsSFiniteKernel N] in
theorem largest_cdf (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α)
    (hd : MeasurableSet D) (hf : volume D ≠ ∞) (hr : 0 < r) :
    P {ω | largest D (N ω) ≤ ENNReal.ofReal r} =
      ENNReal.ofReal (Real.exp (-(volume.real D * r ^ (-α)))) := by
  simp_rw [largest_le _ _ hr.le]
  rw [measure_count_eq_zero hN (high_meas hd r) (high_finite ha hd hf hr), high_intensity ha hd hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem largest_independent {ι : Type*} (hN : SatisfiesMecke N P (intensity 2 α))
    {B : ι → Set Base} (hm : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Disjoint on B)) :
    iIndepFun (fun i ω => largest (B i) (N ω)) P := by
  have h := iIndepFun_restrict_noise hN (fun i => zone (B i)) (fun i => zone_meas (hm i))
    (fun i j hij => by
      have he : Disjoint (zone (B i)) (zone (B j)) := (hd hij).preimage loc
      rw [disjoint_iff_inter_eq_empty.mp he,measure_empty])
  exact h.comp (fun _ => peak) (fun _ => peak_meas)

end NonlinearEW.Cells
