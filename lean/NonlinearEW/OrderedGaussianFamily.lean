import NonlinearEW.OrderedNormalTilt

/-!
# Gaussian reference array and the matching lognormal law
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive.Normal (v q Centered v_nn q_nn target)
open IndependentArray (logLaw)
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Ω → ℝ} {W Z : Ξ → ℝ} {f : ℝ → ℝ} {A B c d e : ℝ}
variable {ι : Type*} {T : ι → Ω → ℝ} {N : ι → Ξ → ℝ} {a r : ι → ℝ}
variable [Fintype ι]

abbrev reference (a : ι → ℝ) : Measure (ι → ℝ) := Measure.pi (fun i => normal (a i))

def coord (i : ι) (x : ι → ℝ) := x i
def linear (i : ι) (x : ι → ℝ) := 1 + x i

omit [Fintype ι] in
lemma coord_meas (i : ι) : Measurable (coord i) := measurable_pi_apply _

lemma law_coord (a : ι → ℝ) (i : ι) :
    HasLaw (coord i) (normal (a i)) (reference a) :=
  ⟨(coord_meas i).aemeasurable,(measurePreserving_eval (fun i => normal (a i)) i).map_eq⟩

lemma coord_independent (a : ι → ℝ) : iIndepFun coord (reference a) :=
  iIndepFun_pi (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)

lemma linear_independent (a : ι → ℝ) : iIndepFun linear (reference a) :=
  (coord_independent a).comp (fun _ x => 1+x) (fun _ => measurable_const.add measurable_id)

lemma linear_energy (ha : ∀ i, 0 ≤ a i) (i : ι) :
    Energy (reference a) (linear i) (a i) := by
  have he := normal_energy (ha i)
  have hh := law_coord a i
  have hi : Integrable (fun ω => linear i ω ^ 2) (reference a) :=
    hh.integrable_comp he.sq.integrable_sq
  have hm : Measurable (linear i) := measurable_const.add (coord_meas i)
  exact ⟨hm,(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,
    (hh.integral_comp he.sq.integrable_sq.1).trans he.second⟩

theorem law_sum (ha : ∀ i, 0 ≤ a i) (S : Finset ι) :
    HasLaw (∑ i ∈ S, coord i) (normal (∑ i ∈ S, a i)) (reference a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,normal_zero]
    exact ⟨measurable_const.aemeasurable,by
      change (reference a).map (fun _ => (0:ℝ)) = _
      simp⟩
  | @insert i S hi ih =>
    have hd := ((coord_independent a).indepFun_finsetSum_of_notMem coord_meas hi).symm
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨(law_coord a i).aemeasurable.add ih.aemeasurable,?_⟩
    have hv : (∑ i ∈ S, a i) ≥ 0 := Finset.sum_nonneg (fun i _ => ha i)
    have h := gaussianReal_add_gaussianReal_of_indepFun hd (law_coord a i) ih
    rw [zero_add,← Real.toNNReal_add (ha i) hv] at h
    exact h

def exactProduct (a : ι → ℝ) (x : ι → ℝ) :=
  ∏ i, tilt (a i) (x i)

def euler (ι : Type*) [Fintype ι] : (ι → ℝ) → ℝ :=
  ∏ i : ι, linear i

lemma exactProduct_eq (a : ι → ℝ) :
    exactProduct a = tilt (∑ i, a i) ∘ (∑ i, coord i) := by
  funext ω
  simp only [exactProduct,tilt,← exp_sum,comp_apply,Finset.sum_apply,coord,Finset.sum_sub_distrib,
    Finset.sum_div]

lemma law_exact (ha : ∀ i, 0 ≤ a i) :
    HasLaw (exactProduct a) ((gaussianReal 0 1).map (logLaw (∑ i, a i))) (reference a) := by
  let b := ∑ i, a i
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => ha i
  have he : (gaussianReal 0 1).map (logLaw b) = (normal b).map (tilt b) := by
    rw [← normal_map hb,Measure.map_map (tilt_meas _) (by fun_prop)]
    rfl
  rw [he,exactProduct_eq]
  exact HasLaw.comp (show HasLaw (tilt b) ((normal b).map (tilt b)) (normal b) from
    ⟨(tilt_meas b).aemeasurable,rfl⟩) (law_sum ha _)

omit [IsProbabilityMeasure P] in
lemma tilt_of_law (h : HasLaw X (normal A) P) (ha : 0 ≤ A) :
    MemLp (tilt A ∘ X) 2 P ∧ v P (tilt A ∘ X) = exp A := by
  have hp := tilt_mem A
  have hm := (tilt_meas A).comp_aemeasurable h.aemeasurable
  have hi : Integrable (fun ω => (tilt A ∘ X) ω ^ 2) P := h.integrable_comp hp.integrable_sq
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,
    (h.integral_comp hp.integrable_sq.1).trans (tilt_second ha)⟩

theorem exact_square (ha : ∀ i, 0 ≤ a i) :
    MemLp (exactProduct a) 2 (reference a) ∧
    v (reference a) (exactProduct a) = exp (∑ i, a i) := by
  rw [exactProduct_eq]
  exact tilt_of_law (law_sum ha Finset.univ) (Finset.sum_nonneg fun i _ => ha i)

theorem euler_square (ha : ∀ i, 0 ≤ a i) :
    MemLp (euler ι) 2 (reference a) ∧
      v (reference a) (euler ι) = ∏ i, (1+a i) ∧
      v (reference a) (euler ι) ≤ exp (∑ i, a i) :=
  energy_prod (linear_independent _) (linear_energy ha) Finset.univ

theorem mixed_product (ha : ∀ i, 0 ≤ a i) :
    (∫ ω, euler ι ω * exactProduct a ω ∂reference a) = ∏ i, (1+a i) := by
  let F (i : ι) (x : ℝ) := (1+x) * tilt (a i) x
  have hm (i : ι) : Measurable (F i) :=
    (measurable_const.add measurable_id).mul (tilt_meas _)
  simp only [euler,exactProduct,Finset.prod_apply,← Finset.prod_mul_distrib]
  have hi := (coord_independent a).integral_fun_prod_comp (f:=F)
    (fun i => (coord_meas i).aemeasurable) (fun i => (hm i).aestronglyMeasurable)
  refine hi.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact ((law_coord a i).integral_comp (hm i).aestronglyMeasurable).trans (mixed (ha i))

theorem euler_loss (ha : ∀ i, 0 ≤ a i) :
    v (reference a) (fun ω => exactProduct a ω - euler ι ω) =
      exp (∑ i, a i) - ∏ i, (1+a i) := by
  rw [sub_square (euler_square ha).1 (exact_square ha).1,(exact_square ha).2,
    (euler_square ha).2.1,mixed_product ha]
  ring

end Rate
end NonlinearEW.Ordered
