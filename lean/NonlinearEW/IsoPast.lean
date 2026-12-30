import NonlinearEW.IsoProcess

/-! The complete, right-continuous natural filtration and independence across time gaps. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

abbrev H (d : ℕ) := Lp ℝ 2 (base d)

def Before {d : ℕ} (s : ℝ≥0) (x : H d) : Prop :=
  ∀ᵐ y ∂base d, (s:ℝ) < y.1 → x y = 0

def After {d : ℕ} (s : ℝ≥0) (x : H d) : Prop :=
  ∀ᵐ y ∂base d, y.1 ≤ (s:ℝ) → x y = 0

abbrev Past (d : ℕ) (s : ℝ≥0) := { x : H d // Before s x }

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Family (H d) P)

theorem disjoint_inner {s : ℝ≥0} {x y : H d} (hx : Before s x) (hy : After s y) :
    ⟪x,y⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hx,hy] with z hz hw
  rcases le_or_gt z.1 (s:ℝ) with h|h
  · simp [hw h]
  · simp [hz h]

namespace Family

def record (s : ℝ≥0) (ω : Ω) (x : Past d s) := f.W x.val ω

def raw : Filtration ℝ≥0 m :=
  ⟨fun s => MeasurableSpace.comap (f.record s) inferInstance, by
    intro s t h
    let push (x : Past d s) : Past d t :=
      ⟨x.val, x.property.mono (fun _ hx hlt => hx (lt_of_le_of_lt h hlt))⟩
    rintro A ⟨D,hD,rfl⟩
    let g (w : Past d t → ℝ) (x : Past d s) := w (push x)
    have hm : Measurable g := Measurable.of_eval fun i => measurable_pi_apply (push i)
    exact ⟨g ⁻¹' D, hm hD, rfl⟩
   ,fun s => (Measurable.of_eval (fun x => f.meas (x : Past d s).val)).comap_le⟩

def filtration : Filtration ℝ≥0 m := usualAugmentation f.raw P

instance [P.IsComplete] : f.filtration.IsComplete P := by
  constructor
  intro A ha s
  refine Transport.complete_past f.raw P s A
    ⟨Measure.IsComplete.out' _ ha,∅,@MeasurableSet.empty _ (f.raw s),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp ha] with ω hω
  simp [hω]

instance : f.filtration.IsRightContinuous := by
  unfold filtration usualAugmentation
  dsimp only
  infer_instance

omit [IsProbabilityMeasure P] in
lemma adapted (s : ℝ≥0) (x : H d) (hx : Before s x) :
    Measurable[f.filtration s] ⇑(f.W x) := by
  have hr : Measurable[f.raw s] ⇑(f.W x) :=
    (measurable_pi_apply (⟨x,hx⟩ : Past d s)).comp (comap_measurable (f.record s))
  refine hr.mono ?_ le_rfl
  intro A ha
  exact Transport.complete_past f.raw P s A ⟨f.raw.le s _ ha,A,ha,Eventually.of_forall fun _ => Iff.rfl⟩

theorem independent_raw (s : ℝ≥0) (y : H d) (hy : After s y) :
    IndepFun (f.record s) (f.W y) P := by
  let X (x : Past d s) := ⇑(f.W x.val)
  let Y (_ : Unit) := ⇑(f.W y)
  let F : Past d s ⊕ Unit → H d := Sum.elim Subtype.val (fun _ => y)
  have h : IsGaussianProcess (Sum.elim X Y) P := by
    have he : Sum.elim X Y = fun i => ⇑(f.W (F i)) := by funext i; cases i <;> rfl
    rw [he]
    exact f.process F
  have hh := h.indepFun_of_covariance_eq_zero
    (fun i => (f.meas i.val).aemeasurable) (fun _ => (f.meas y).aemeasurable)
    (fun x _ => (f.cov x.val y).trans (disjoint_inner x.property hy))
  exact hh.comp measurable_id (measurable_pi_apply ())

lemma future_gap {s r : ℝ≥0} (hs : s < r) (y : H d) (hy : After r y)
    {Z : Ω → ℝ} (hz : Measurable[f.filtration s] Z) : IndepFun Z (f.W y) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B ha hb
  obtain ⟨S,hs',he⟩ := exists_raw_at_later (F:=f.raw) (P:=P) hs (hz ha)
  have hA : Z ⁻¹' A =ᵐ[P] S := he
  have hB : Z ⁻¹' A ∩ (⇑(f.W y) ⁻¹' B) =ᵐ[P] S ∩ (⇑(f.W y) ⁻¹' B) := by
    filter_upwards [he] with ω hω
    exact and_congr_left' hω
  rw [measure_congr hB, measure_congr hA]
  obtain ⟨D,hD,rfl⟩ := hs'
  exact (f.independent_raw r y hy).measure_inter_preimage_eq_mul D B hD hb

end Family

end NonlinearEW.Canonical
