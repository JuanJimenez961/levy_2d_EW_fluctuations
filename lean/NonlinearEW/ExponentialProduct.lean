import NonlinearEW.PrekopaLimit
import NonlinearEW.CellBasic

/-!
# The product of unit exponential laws
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open Prekopa

def unitExp : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-x)))

lemma int_exp_neg : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0

lemma unitExp_apply {A : Set ℝ} (hA : MeasurableSet A) :
    unitExp A = ENNReal.ofReal (∫ x in A ∩ Ioi 0, Real.exp (-x)) := by
  rw [unitExp,withDensity_apply _ hA, Measure.restrict_restrict hA]
  exact (ofReal_integral_eq_lintegral_ofReal (int_exp_neg.mono_set inter_subset_right)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm

lemma unitExp_tail {r : ℝ} (hr : 0 ≤ r) : unitExp (Ioi r) =
    ENNReal.ofReal (Real.exp (-r)) := by
  rw [unitExp_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hr)]
  congr 1
  simpa using integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) r

lemma unitExp_mem : ∀ᵐ x ∂unitExp, 0 < x :=
  (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)

instance : IsProbabilityMeasure unitExp := by
  constructor
  rw [unitExp_apply MeasurableSet.univ,univ_inter]
  have h : ∫ x : ℝ in Ioi 0, Real.exp (-x) = 1 := by
    simpa using integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0
  rw [h, ENNReal.ofReal_one]

lemma unitExp_Ici {r : ℝ} (hr : 0 < r) : unitExp (Ici r) =
    ENNReal.ofReal (Real.exp (-r)) := by
  rw [← unitExp_tail hr.le,unitExp_apply measurableSet_Ici, unitExp_apply measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hr.le), inter_eq_left.mpr (Ici_subset_Ioi.mpr hr),
    integral_Ici_eq_integral_Ioi]

def iidExp (n : ℕ) : Measure (Vec n) := Measure.pi fun _ => unitExp

theorem iidExp_apply {n : ℕ} {A : Set (Vec n)} (hA : MeasurableSet A) :
    iidExp n A = ENNReal.ofReal (∫ x in A ∩ orthant n, Prekopa.density x) := by
  let m := (volume.restrict (orthant n)).withDensity (fun x => ENNReal.ofReal (Prekopa.density x))
  have hm (B : Set (Vec n)) (hB : MeasurableSet B) :
      m B = ENNReal.ofReal (∫ x in B ∩ orthant n, Prekopa.density x) := by
    unfold m
    rw [withDensity_apply _ hB, Measure.restrict_restrict hB]
    exact (ofReal_integral_eq_lintegral_ofReal ((Prekopa.int_density n).mono_set inter_subset_right)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  suffices hh : iidExp n = m by rw [hh]; exact hm _ hA
  apply Measure.pi_eq
  intro s hs
  rw [hm _ (MeasurableSet.univ_pi hs)]
  simp_rw [unitExp_apply (hs _)]
  have hset : (univ.pi s) ∩ orthant n = univ.pi (fun i => s i ∩ Ioi 0) := by
    ext x
    simp only [mem_inter_iff, mem_orthant, mem_univ_pi, forall_and, mem_Ioi]
  rw [hset, volume_pi, Measure.restrict_pi_pi]
  have ep : (Prekopa.density : Vec n → ℝ) = fun x => ∏ i, Real.exp (-x i) := by
    funext x
    rw [Prekopa.density, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [ep, integral_fintype_prod_eq_prod (fun _ x => Real.exp (-x)),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)]

lemma iidExp_real {n : ℕ} {T : Vec n → ℝ} (hm : Measurable T) (u : ℝ) :
    (iidExp n).real {x | T x ≤ u} = level T u := by
  have hs := measurableSet_le hm (measurable_const (a:=u))
  rw [Measure.real, iidExp_apply hs, level, setIntegral_indicator hs, inter_comm,
    ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

end NonlinearEW.Cells
