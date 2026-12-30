import NonlinearEW.OrderedEuler

/-!
# Gaussian replacement for a finite independent row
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

def BlockLaw (P : Measure Ω) (X : Ω → ℝ) (e : ℝ) :=
  LipCost P X (gaussianReal 0 1) (fun z => √(v P X)*z) e

omit [IsProbabilityMeasure P] in
lemma BlockLaw.scale (h : BlockLaw P X e) (hA : 0 < A) :
    BlockLaw P (fun ω => A*X ω) (A*e) := by
  unfold BlockLaw
  rw [Positive.Normal.v_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hA.le]
  simp_rw [mul_assoc]
  exact LipCost.scale h hA

omit [IsProbabilityMeasure P] in
lemma BlockLaw.coord [Fintype ι] (h : BlockLaw P X e)
    (i : ι) (ha : a i = v P X) :
    LipCost P (fun ω => 1 + X ω) (reference a) (linear i) e := by
  refine LipCost.translate (Z:=Rate.coord i) ?_ 1
  intro f hf
  have hl := (law_coord a i).integral_comp hf.continuous.aestronglyMeasurable
  rw [ha,← target_eq (v_nn P X) hf.continuous.measurable] at hl
  change |(∫ ω, f (X ω) ∂P) - (∫ x, (f ∘ Rate.coord i) x ∂reference a)| ≤ _
  rw [hl]
  exact h f hf

lemma replace_finite [Fintype ι] (hc : ∀ i, Centered P (T i)) (hi : iIndepFun T P)
    (hr : ∀ i, 0 ≤ r i) (he : ∀ i, BlockLaw P (T i) (r i)) :
    LipCost P (fun ω => ∏ i, (1 + T i ω)) (reference (fun i => v P (T i))) (euler ι)
      (exp (∑ i, v P (T i)) * ∑ i, r i) := by
  let U (i : ι) (ω : Ω) := 1 + T i ω
  let b (i : ι) := v P (T i)
  have hI : iIndepFun U P := hi.comp (fun _ x => 1+x) (fun _ => measurable_const.add measurable_id)
  have ha (i : ι) : 0 ≤ b i := v_nn _ _
  rw [show (fun ω => ∏ i, (1+T i ω)) = ∏ i, U i by
    funext ω; rw [Finset.prod_apply]]
  exact LipCost.tensor hI (linear_independent _) (fun i => Energy.shifted (hc i))
    (linear_energy ha) ha hr (fun i => (he i).coord i rfl) Finset.univ

theorem product_cost_finite [Fintype ι] (hc : ∀ i, Centered P (T i)) (hi : iIndepFun T P)
    (hr : ∀ i, 0 ≤ r i) (he : ∀ i, BlockLaw P (T i) (r i))
    (hd : ∑ i, v P (T i) ≤ d) (hA : 0 ≤ A) (ha : A ≤ d)
    (hB : 0 < B) (hv : exp d * ∑ i, v P (T i)^2 ≤ B^2)
    (hl : exp d * |A-∑ i, v P (T i)| ≤ B^2) :
    LipCost P (fun ω => ∏ i, (1 + T i ω)) (gaussianReal 0 1) (logLaw A)
      (exp d * (∑ i, r i) + B + B) := by
  have hp := replace_finite hc hi hr he
  have hh := hp.mono (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd)
    (Finset.sum_nonneg fun i _ => hr i))
  have h₁ := LipCost.reference_bound (a:=fun i => v P (T i)) (fun _ => v_nn ..) hd hB hv
  have h₂ := LipCost.vary (Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => v P (T i))
    (fun _ _ => v_nn ..)) hA hd ha hB hl
  exact (hh.trans h₁).trans h₂

theorem product_cost {Z : ℕ → Ω → ℝ} {r : ℕ → ℝ} (J : ℕ)
    (hc : ∀ i, Centered P (Z i)) (hi : iIndepFun Z P)
    (hr : ∀ i < J, 0 ≤ r i) (he : ∀ i < J, BlockLaw P (Z i) (r i))
    (hd : ∑ i ∈ Finset.range J, v P (Z i) ≤ d) (hA : 0 ≤ A) (ha : A ≤ d)
    (hB : 0 < B) (hv : exp d * ∑ i ∈ Finset.range J, v P (Z i)^2 ≤ B^2)
    (hl : exp d * |A-∑ i ∈ Finset.range J, v P (Z i)| ≤ B^2) :
    LipCost P (productOf Z J) (gaussianReal 0 1) (logLaw A)
      (exp d * (∑ i ∈ Finset.range J, r i) + B + B) := by
  simp only [← Fin.sum_univ_eq_sum_range] at hd hv hl ⊢
  have hp := product_cost_finite (T:=fun i : Fin J => Z i) (r:=fun i : Fin J => r i)
    (fun _ => hc _) (hi.precomp Fin.val_injective) (fun i => hr _ i.isLt)
    (fun i => he _ i.isLt) hd hA ha hB hv hl
  rwa [show (fun ω => ∏ i : Fin J, (1 + Z i ω)) = productOf Z J from
    funext fun ω => Fin.prod_univ_eq_prod_range (fun i => 1+Z i ω) J] at hp

end Rate
end NonlinearEW.Ordered
