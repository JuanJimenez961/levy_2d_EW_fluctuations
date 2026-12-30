import NonlinearEW.PrekopaOne

/-!
# Prékopa–Leindler for continuous densities on a finite box
-/
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Prekopa
variable {a b p q : ℝ}

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
def box (n : ℕ) (a b : ℝ) : Set (Vec n) := Icc (fun _ => a) (fun _ => b)

lemma measurable_box : MeasurableSet (box n a b) := measurableSet_Icc
lemma box_iff {x : Vec n} : x ∈ box n a b ↔ ∀ i, x i ∈ Icc a b :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

def push (x : ℝ) (v : Vec n) : Vec (n+1) := Fin.cons x v

lemma push_in {x : ℝ} {v : Vec n} (hx : x ∈ Icc a b) (hv : v ∈ box n a b) :
    push x v ∈ box (n+1) a b := by
  rw [box_iff]
  intro i
  cases i using Fin.cases
  · simpa [push]
  · simpa [push] using box_iff.mp hv _

lemma cont_push_left (v : Vec n) : Continuous (fun x => push x v) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp [push, continuous_const, continuous_id']

lemma cont_push_right (x : ℝ) : Continuous (push x : Vec n → Vec (n+1)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp [push, continuous_apply, continuous_const]

lemma push_mix (p q x y : ℝ) (v w : Vec n) :
    push (p*x+q*y) (p • v + q • w) = p • push x v + q • push y w := by
  ext i
  cases i using Fin.cases <;> simp [push]

def slice (a b : ℝ) (f : Vec (n+1) → ℝ) (v : Vec n) := ∫ t in Icc a b, f (push t v)

lemma slice_eq (hab : a < b) (f : Vec (n+1) → ℝ) (v : Vec n) :
    slice a b f v = mass a b (fun t => f (push t v)) := by
  rw [slice, mass, intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]

lemma cont_slice {f : Vec (n+1) → ℝ} (hf : ContinuousOn f (box (n+1) a b)) :
    ContinuousOn (slice a b f) (box n a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (F := fun v x => f (push x v)) _ _
    (integrable_const C) _
  · intro v hv
    exact (hf.comp (cont_push_left v).continuousOn
      (fun _ hx => push_in hx hv)).aestronglyMeasurable measurableSet_Icc
  · intro v hv
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hC _ (push_in ht hv)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hf.comp (cont_push_right t).continuousOn fun _ hv => push_in ht hv

lemma box_vol (n : ℕ) (a b : ℝ) : (volume : Measure (Vec n)).restrict (box n a b) =
    Measure.pi (fun _ : Fin n => volume.restrict (Icc a b)) := by
  rw [volume_pi, box, ← pi_univ_Icc, Measure.restrict_pi_pi]

lemma int_slice {f : Vec (n+1) → ℝ} (hf : ContinuousOn f (box (n+1) a b)) :
    ∫ v in box (n+1) a b, f v = ∫ v in box n a b, slice a b f v := by
  have hi : IntegrableOn f (box (n+1) a b) := hf.integrableOn_Icc
  have H := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Icc a b)) 0).symm
  rw [IntegrableOn, box_vol, ← H.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hi
  rw [box_vol, box_vol, ← H.integral_comp' f]
  simpa only [slice, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Function.comp_def, push, Fin.zero_succAbove] using! integral_prod_symm _ hi


lemma pos_slice (hab : a < b) {f : Vec (n+1) → ℝ} (hf : ContinuousOn f (box (n+1) a b))
    (hp : ∀ x ∈ box (n+1) a b, 0 < f x) (v : Vec n) (hv : v ∈ box n a b) :
    0 < slice a b f v := by
  rw [slice_eq hab]
  exact mass_pos hab (hf.comp (cont_push_left v).continuousOn (fun _ hx => push_in hx hv))
    fun _ hx => hp _ (push_in hx hv)

theorem box_PL (hab : a < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : p+q = 1)
    {f g h : Vec n → ℝ} (hf : ContinuousOn f (box n a b)) (hg : ContinuousOn g (box n a b))
    (hh : ContinuousOn h (box n a b)) (hf' : ∀ x ∈ box n a b, 0 < f x)
    (hg' : ∀ x ∈ box n a b, 0 < g x)
    (hmix : ∀ x ∈ box n a b, ∀ y ∈ box n a b, f x ^ p * g y ^ q ≤ h (p • x + q • y)) :
    (∫ x in box n a b, f x) ^ p * (∫ x in box n a b, g x) ^ q ≤ ∫ x in box n a b, h x := by
  induction n with
  | zero =>
    have hv : (default : Vec 0) ∈ box 0 a b := box_iff.mpr fun i => Fin.elim0 i
    have e : (p • (default : Vec 0) + q • (default : Vec 0)) = default := Subsingleton.elim _ _
    simp only [box_vol, integral_unique, Measure.real, Measure.pi_univ, Finset.univ_eq_empty,
      Finset.prod_empty, ENNReal.toReal_one, one_smul]
    have hh' := hmix _ hv _ hv
    rw [e] at hh'
    convert hh' using 3 <;> exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    rw [int_slice hf, int_slice hg, int_slice hh]
    apply ih (cont_slice hf) (cont_slice hg) (cont_slice hh)
      (pos_slice hab hf hf') (pos_slice hab hg hg')
    intro v hv w hv'
    have hw' : p • v + q • w ∈ box n a b := convex_Icc _ _ hv hv' hp hq hw
    rw [slice_eq hab, slice_eq hab, slice_eq hab]
    apply interval hab hp hq hw
      (hf.comp (cont_push_left v).continuousOn (fun _ hx => push_in hx hv))
      (hg.comp (cont_push_left w).continuousOn (fun _ hx => push_in hx hv'))
      (hh.comp (cont_push_left _).continuousOn (fun _ hx => push_in hx hw'))
      (fun _ hx => hf' _ (push_in hx hv)) (fun _ hx => hg' _ (push_in hx hv'))
    intro x hx y hy
    simpa only [Function.comp_apply, push_mix] using hmix _ (push_in hx hv) _ (push_in hy hv')

end NonlinearEW.Prekopa
