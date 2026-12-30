import NonlinearEW.OrderedGaussianFamily

/-!
# Euler error and changes of Gaussian variance

Each bound follows from a second-moment computation on one Gaussian
space. The bounds do not require positive lower bounds on variances.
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

lemma exp_gap (hAB : A ≤ B) (hB : B ≤ d) :
    exp B - exp A ≤ exp d * (B-A) := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (A-B)) (exp_pos B).le
  rw [← exp_add,add_sub_cancel] at hh
  exact le_trans (show exp B - exp A ≤ exp B * (B-A) by linarith)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hB) (sub_nonneg.mpr hAB))

lemma product_lower (ha : ∀ i, 0 ≤ a i) (S : Finset ι) :
    exp ((∑ i ∈ S, a i) - ∑ i ∈ S, a i ^ 2) ≤ ∏ i ∈ S, (1+a i) := by
  have hp (i : ι) : 0 < 1+a i := add_pos_of_pos_of_nonneg zero_lt_one (ha i)
  rw [← Real.le_log_iff_exp_le (Finset.prod_pos (fun i _ => hp i)),
    log_prod (fun i _ => (hp i).ne'),← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => (log_var (ha i)).1

lemma product_defect (ha : ∀ i, 0 ≤ a i) (S : Finset ι)
    (hd : ∑ i ∈ S, a i ≤ d) :
    exp (∑ i ∈ S, a i) - (∏ i ∈ S, (1+a i)) ≤ exp d * ∑ i ∈ S, a i ^ 2 := by
  refine (sub_le_sub_left (product_lower ha S) _).trans ?_
  have h := exp_gap
    (sub_le_self _ (Finset.sum_nonneg (s:=S) (f:=fun i => a i ^ 2) fun i _ => sq_nonneg _)) hd
  rwa [sub_sub_cancel] at h

lemma logLaw_meas (A : ℝ) : Measurable (logLaw A) := by unfold logLaw; fun_prop

lemma logLaw_second (hA : 0 ≤ A) :
    MemLp (logLaw A) 2 (gaussianReal 0 1) ∧ v (gaussianReal 0 1) (logLaw A) = exp A :=
  tilt_of_law (X:=fun x : ℝ => √A*x) ⟨by fun_prop,normal_map hA⟩ hA

lemma logLaw_cross (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ z, logLaw A z * logLaw B z ∂gaussianReal 0 1) = exp (√A * √B) := by
  have he (z : ℝ) : logLaw A z * logLaw B z = exp ((√A+√B)*z + (-(A+B)/2)) := by
    rw [logLaw,logLaw,← exp_add]
    congr 1
    ring
  simp_rw [he]
  have hr := exp_integral (s:=√A+√B) (r:=-(A+B)/2) (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [show normal 1 = gaussianReal 0 1 by simp [normal]] at hr
  refine hr.trans ?_
  congr 1
  nlinarith [sq_sqrt hA,sq_sqrt hB]

theorem logLaw_variance (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ d) (hb : B ≤ d) :
    v (gaussianReal 0 1) (fun z => logLaw B z - logLaw A z) ≤ exp d * |B-A| := by
  rw [sub_square (logLaw_second hA).1 (logLaw_second hB).1,
    (logLaw_second hA).2,(logLaw_second hB).2,logLaw_cross hA hB]
  rcases le_total A B with h|h
  · have hh : A ≤ √A * √B := (Real.mul_self_sqrt hA).symm.trans_le
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.exp_le_exp.mpr hh,exp_gap h hb]
  · have hh : B ≤ √A * √B := (Real.mul_self_sqrt hB).symm.trans_le
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg _))
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.exp_le_exp.mpr hh,exp_gap h ha]

lemma LipCost.of_square (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (he : 0 < e)
    (h : v P (fun ω => Y ω-X ω) ≤ e^2) : LipCost P X P Y e := by
  intro f hf
  rw [abs_sub_comm]
  exact (Positive.Normal.lip_diff (hY.integrable (by norm_num))
    (hX.integrable (by norm_num)) hf).trans (l1_of_square hY hX he h)

lemma LipCost.vary (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ d) (hb : B ≤ d)
    (he : 0 < e) (hh : exp d * |B-A| ≤ e^2) :
    LipCost (gaussianReal 0 1) (logLaw A) (gaussianReal 0 1) (logLaw B) e :=
  LipCost.of_square (logLaw_second hA).1 (logLaw_second hB).1 he
    ((logLaw_variance hA hB ha hb).trans hh)

theorem LipCost.reference_bound [Fintype ι] (ha : ∀ i, 0 ≤ a i) (hd : ∑ i, a i ≤ d)
    (he : 0 < e) (hh : exp d * ∑ i, a i^2 ≤ e^2) :
    LipCost (reference a) (euler ι) (gaussianReal 0 1) (logLaw (∑ i, a i)) e := by
  have hl : LipCost (reference a) (euler ι) (reference a) (exactProduct a) e :=
    LipCost.of_square (euler_square ha).1 (exact_square ha).1 he
      ((euler_loss ha).trans_le ((product_defect ha _ hd).trans hh))
  intro f hf
  have h₁ := (law_exact ha).integral_comp hf.continuous.aestronglyMeasurable
  rw [integral_map (logLaw_meas _).aemeasurable hf.continuous.aestronglyMeasurable] at h₁
  rw [← h₁]
  exact hl _ hf

end Rate
end NonlinearEW.Ordered
