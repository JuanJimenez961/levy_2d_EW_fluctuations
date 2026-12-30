import NonlinearEW.OrderedMecke

/-!
# Linearity on the L¹ domain

The duality formula tested against the sign of the discrepancy gives
linearity and invariance under almost-everywhere changes of the kernel.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}

omit [Zero X] [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma mul_observable {f : Ω → ℝ} (hf : Integrable f P)
    {H : Env X → ℝ} (hm : Measurable H) {B : ℝ} (hb : ∀ m, |H m| ≤ B) :
    Integrable (fun ω => f ω * H (N ω)) P :=
  hf.mul_bdd (hm.comp N.measurable).aestronglyMeasurable (c:=B) (ae_of_all _ fun _ => hb _)

omit [Zero X] [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma observable_ext {f g : Env X → ℝ} (hm : Measurable f) (hn : Measurable g)
    (hf : Integrable (fun ω => f (N ω)) P) (hg : Integrable (fun ω => g (N ω)) P)
    (h : ∀ H : Env X → ℝ, Measurable H → (∀ m, |H m| ≤ 1) →
      (∫ ω, f (N ω) * H (N ω) ∂P) = ∫ ω, g (N ω) * H (N ω) ∂P) :
    (fun ω => f (N ω)) =ᵐ[P] (fun ω => g (N ω)) := by
  let H := fun m => if g m ≤ f m then (1:ℝ) else -1
  have hH : Measurable H := Measurable.ite (measurableSet_le hn hm) measurable_const measurable_const
  have hB : ∀ m, |H m| ≤ 1 := fun m => by unfold H; split <;> simp
  have he (m : Env X) : |f m - g m| = f m * H m - g m * H m := by
    unfold H
    split
    · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  have hz : (∫ ω, |f (N ω) - g (N ω)| ∂P) = 0 := by
    simp_rw [he]
    rw [integral_sub (mul_observable hf hH hB) (mul_observable hg hH hB),h H hH hB,sub_self]
  have ha : Integrable (fun ω => |f (N ω) - g (N ω)|) P := (hf.sub hg).norm
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) ha).mp hz] with ω hw
  exact sub_eq_zero.mp (abs_eq_zero.mp hw)

theorem I_add (hN : SatisfiesMecke N P μ) (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable F (simplex μ k t)) (hj : Integrable G (simplex μ k t)) :
    (fun ω => I μ k t (fun p => F p + G p) (N ω)) =ᵐ[P]
      (fun ω => I μ k t F (N ω) + I μ k t G (N ω)) := by
  have hm : Measurable (fun p => F p + G p) := hf.add hg
  have h₁ := I_integrable hN hf hi
  have h₂ := I_integrable hN hg hj
  refine observable_ext (f:=I μ k t (fun p => F p + G p))
    (g:=fun m => I μ k t F m + I μ k t G m) (measurable_I hm)
    ((measurable_I hf).add (measurable_I hg)) (I_integrable hN hm (hi.add hj)) (h₁.add h₂) ?_
  intro H hH hB
  rw [duality hN hm (hi.add hj) hH hB]
  simp only [add_mul]
  rw [integral_add (mul_observable h₁ hH hB) (mul_observable h₂ hH hB),
    duality hN hf hi hH hB,duality hN hg hj hH hB]
  exact integral_add (integrable_mul_expectedD hH hB hi _) (integrable_mul_expectedD hH hB hj _)

theorem I_sub (hN : SatisfiesMecke N P μ) (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable F (simplex μ k t)) (hj : Integrable G (simplex μ k t)) :
    (fun ω => I μ k t (fun p => F p - G p) (N ω)) =ᵐ[P]
      (fun ω => I μ k t F (N ω) - I μ k t G (N ω)) := by
  have ha := I_add (G:=fun p => -1 * G p) hN hf (measurable_const.mul hg) hi (hj.const_mul (-1))
  simp only [I_const_mul] at ha
  simpa only [neg_one_mul,sub_eq_add_neg] using ha

theorem I_congr (hN : SatisfiesMecke N P μ) (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable F (simplex μ k t)) (h : F =ᵐ[simplex μ k t] G) :
    (fun ω => I μ k t F (N ω)) =ᵐ[P] (fun ω => I μ k t G (N ω)) := by
  have hj := hi.congr h
  refine observable_ext (f:=I μ k t F) (g:=I μ k t G)
    (measurable_I hf) (measurable_I hg) (I_integrable hN hf hi) (I_integrable hN hg hj) ?_
  intro H hH hB
  rw [duality hN hf hi hH hB,duality hN hg hj hH hB]
  exact integral_congr_ae (h.mono fun _ he => congrArg (· * _) he)

theorem I_sum {ι : Type*} (hN : SatisfiesMecke N P μ) (U : Finset ι) (f : ι → Path X → ℝ)
    (hf : ∀ i ∈ U, Measurable (f i)) (hi : ∀ i ∈ U, Integrable (f i) (simplex μ k t)) :
    (fun ω => I μ k t (fun p => ∑ i ∈ U, f i p) (N ω)) =ᵐ[P]
      (fun ω => ∑ i ∈ U, I μ k t (f i) (N ω)) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ae_of_all _ fun _ => I_zero_kernel μ k t _
  | @insert i U hiU ih =>
    have hm := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hi' := fun j hj => hi j (Finset.mem_insert_of_mem hj)
    have ha := I_add (G:=fun p => ∑ j ∈ U, f j p) hN (hf i (Finset.mem_insert_self _ _))
      (Finset.measurable_sum _ hm) (hi i (Finset.mem_insert_self _ _)) (integrable_finsetSum _ hi')
    simp only [Finset.sum_insert hiU]
    filter_upwards [ha,ih hm hi'] with ω h₁ h₂
    rw [h₁,h₂]

end NonlinearEW.Ordered
