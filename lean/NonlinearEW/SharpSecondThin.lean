import NonlinearEW.SharpSecondPairing
import NonlinearEW.SharpSecondSides
import NonlinearEW.PositiveSelectedHeat

/-!
# The thin ordered witness in the original coordinates
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)
namespace Thin

variable {d r : ℝ}

def spot (d r : ℝ) := {u : SpaceTime 2 | d ≤ u.1 ∧ u.1 < D.t ∧ ‖u.2‖ ≤ r ∧ 0 < D.phi u}

def region (r : ℝ) : Set (SpaceTime 2) :=
  Ioo (0:ℝ) D.t ×ˢ Metric.closedBall (0 : Space 2) (r+1)

def gap (α : ℝ) := Real.exp (-1 / (2-α))
def ceiling (α : ℝ) := Real.exp (-2 / (2-α))
def level (α : ℝ) := ceiling α * Stein.cutoff α
def width (d : ℝ) := min 1 (d/2)
def lag (α d : ℝ) : Set ℝ := Icc (gap α) (width d)

def near (α d : ℝ) (r : SpaceTime 2) : Set (SpaceTime 2) :=
  {v | r.1-v.1 ∈ lag α d ∧ ‖v.2-r.2‖ ≤ Real.sqrt (r.1-v.1)}

def mask (α d r : ℝ) (z y : Z) : Prop :=
  (z.1,z.2.1) ∈ spot D d r ∧ (y.1,y.2.1) ∈ near α d (z.1,z.2.1) ∧
    z.2.2 ≤ level α ∧ y.2.2 ≤ level α

open scoped Classical in
def L (α β a b d r : ℝ) (z y : Z) :=
  if mask D α d r z y then K D α β a b z y else 0

def atomSet (a r : ℝ) := {z : Z | (z.1,z.2.1) ∈ region D r ∧ a < z.2.2}

lemma spot_meas (d r : ℝ) : MeasurableSet (spot D d r) :=
  (measurableSet_le (measurable_const (a:=d)) measurable_fst).inter
    ((measurableSet_lt measurable_fst (measurable_const (a:=D.t))).inter
      ((measurableSet_le measurable_snd.norm (measurable_const (a:=r))).inter
        (measurableSet_lt (measurable_const (a:=(0:ℝ))) (phi_meas D))))

lemma region_meas (r : ℝ) : MeasurableSet (region D r) :=
  measurableSet_Ioo.prod measurableSet_closedBall

lemma region_finite (r : ℝ) : volume (region D r) ≠ ∞ := by
  rw [region,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

lemma near_meas (α d : ℝ) :
    MeasurableSet {v : SpaceTime 2 × SpaceTime 2 | v.2 ∈ near α d v.1} :=
  ((measurable_fst.fst.sub measurable_snd.fst) measurableSet_Icc).inter
    (measurableSet_le (measurable_snd.snd.sub measurable_fst.snd).norm
      (measurable_fst.fst.sub measurable_snd.fst).sqrt)

lemma L_meas (α β a b d r : ℝ) : Measurable (uncurry (L D α β a b d r)) := by
  have hu : Measurable (fun v : Z × Z => (v.1.1,v.1.2.1)) :=
    measurable_fst.fst.prodMk measurable_fst.snd.fst
  have hv : Measurable (fun v : Z × Z => (v.2.1,v.2.2.1)) :=
    measurable_snd.fst.prodMk measurable_snd.snd.fst
  have hm : MeasurableSet {v : Z × Z | mask D α d r v.1 v.2} :=
    (hu (spot_meas D d r)).inter (((hu.prodMk hv) (near_meas α d)).inter
      ((measurableSet_le measurable_fst.snd.snd measurable_const).inter
        (measurableSet_le measurable_snd.snd.snd measurable_const)))
  exact Measurable.ite hm (K_meas D α β a b) measurable_const

lemma atomSet_meas (a r : ℝ) : MeasurableSet (atomSet D a r) :=
  ((measurable_fst.prodMk measurable_snd.fst) (region_meas D r)).inter
    (measurableSet_lt measurable_const measurable_snd.snd)

lemma atomSet_finite (hα : 1 < α) (ha : 0 < a) (r : ℝ) :
    intensity 2 α (atomSet D a r) ≠ ∞ := by
  have h := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Space 2)) (levyMeasure α)).symm
    MeasurableEquiv.prodAssoc
  have he := h.measure_preimage ((region_meas D r).prod
    (measurableSet_Ioi (a:=a))).nullMeasurableSet
  change intensity 2 α (atomSet D a r) = (volume.prod (levyMeasure α))
    (region D r ×ˢ Ioi a) at he
  rw [he,Measure.prod_prod,levyMeasure_Ioi (zero_lt_one.trans hα) ha]
  exact ENNReal.mul_ne_top (region_finite D r) ENNReal.ofReal_ne_top

lemma width_pos (hd : 0 < d) : 0 < width d := lt_min zero_lt_one (half_pos hd)

lemma gap_pos (α : ℝ) : 0 < gap α := Real.exp_pos _
lemma ceiling_pos (α : ℝ) : 0 < ceiling α := Real.exp_pos _

lemma ceiling_le_gap (h₂ : α < 2) : ceiling α ≤ gap α :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (sub_pos.mpr h₂).le)

lemma gap_le_one (h₂ : α < 2) : gap α ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr h₂).le)

lemma level_pos (hα : 1 < α) (h₂ : α < 2) : 0 < level α :=
  mul_pos (ceiling_pos α) (cutoff_pos hα h₂)

lemma level_le (hα : 1 < α) (h₂ : α < 2) : level α ≤ Stein.cutoff α :=
  mul_le_of_le_one_left (cutoff_pos hα h₂).le ((ceiling_le_gap h₂).trans (gap_le_one h₂))

lemma times {u v : SpaceTime 2} (hd : 0 < d) (hu : u ∈ spot D d r)
    (hv : v ∈ near α d u) : 0 < v.1 ∧ v.1 < u.1 := by
  have h₁ := hv.1.2.trans (min_le_right _ _)
  have h₂ := (gap_pos α).trans_le hv.1.1
  exact ⟨by linarith only [hu.1,h₁,hd],by linarith⟩

lemma locations {u v : SpaceTime 2} (hd : 0 < d) (hu : u ∈ spot D d r)
    (hv : v ∈ near α d u) : u ∈ region D r ∧ v ∈ region D r := by
  have ht := times D hd hu hv
  have hdist := hv.2.trans (Real.sqrt_le_one.mpr (hv.1.2.trans (min_le_left _ _)))
  have hu' := hu.2.2.1
  refine ⟨⟨⟨hd.trans_le hu.1,hu.2.1⟩,?_⟩,⟨⟨ht.1,ht.2.trans hu.2.1⟩,?_⟩⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add _ _).trans (by linarith)

end Thin

end NonlinearEW.Sharp
