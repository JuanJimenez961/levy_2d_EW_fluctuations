import NonlinearEW.OrderedMixed

/-!
# One-step recursions for the two comparison series

The unrestricted choice of the next atom leads to a mixed term of
unchanged order. If the atom was marked in the finite difference, the
order drops and the mask is replaced by a difference of sections.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}

lemma head_integral {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}
    [SFinite μ] {f : Path X → ℝ} {r : Atom X → ℝ} (hi : Integrable f (raw μ (n+1)))
    (he : ∀ z, (∫ p, f (push z p) ∂raw μ n) = r z) :
    Integrable r μ ∧ (∫ p, f p ∂raw μ (n+1)) = ∫ z, r z ∂μ := by
  rw [← funext he,integral_raw_step hi]
  have hm := measurable_push (X:=X) (A:=Atom X × Path X) measurable_fst measurable_snd
  rw [raw] at hi
  exact ⟨((integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).mp hi).integral_prod_left,rfl⟩

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma mixedTerm_zero (q : ℝ × (Fin d → ℝ)) :
    mixedTerm N P α w s g c H χ 0 q =
      χ 0 0 * ∫ ω, profileVersion α w s g c q (N ω) * H (N ω) ∂P := by
  simp only [mixedTerm,mobius_zero,response_zero,raw,integral_const,probReal_univ,one_smul]

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma dualTerm_zero (q : ℝ × (Fin d → ℝ)) :
    dualTerm N P α w s g H χ 0 q =
      χ 0 0 * (g q).toReal * ∫ ω, H (N ω) ∂P := by
  simp only [dualTerm,raw,integral_dirac,range_zero,expectedD,D_empty,heatKernel,heatProduct]

omit [IsSFiniteKernel N] in
lemma HeatData.dualTerm_succ (h : HeatData α w s g c)
    (hH : Measurable H) (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (fun z => (link heat w s q z).toReal *
      dualTerm N P α w s g (diff z H) (after χ z) n (z.1,z.2.1)) (intensity d α) ∧
    dualTerm N P α w s g H χ (n+1) q = ∫ z, (link heat w s q z).toReal *
      dualTerm N P α w s g (diff z H) (after χ z) n (z.1,z.2.1) ∂intensity d α := by
  apply head_integral (h.integrable_dual hH hb hχ (n+1) q hq)
  intro z
  rw [dualTerm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [heatKernel,heatProduct,NonlinearEW.Positive.push_zero,
    NonlinearEW.Positive.rest_push,after,expectedD,D_succ,ENNReal.toReal_mul]
  ring

/-- The term obtained by continuing from an unmarked latest atom. -/
def continuation (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) (H : Env (Fin d → ℝ) → ℝ) (χ : ℕ → Path (Fin d → ℝ) → ℝ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (p : Path (Fin d → ℝ)) :=
  mobius χ n p * ∫ z, (link heat w s q z).toReal *
    response N P α w s g c (diff z H) n (z.1,z.2.1) p ∂intensity d α

lemma HeatData.continuation_fubini (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (continuation N P α w s g c H χ n q) (raw (intensity d α) n) ∧
    Integrable (fun z => (link heat w s q z).toReal *
      mixedTerm N P α w s g c (diff z H) χ n (z.1,z.2.1)) (intensity d α) ∧
    (∫ p, continuation N P α w s g c H χ n q p ∂raw (intensity d α) n) =
      ∫ z, (link heat w s q z).toReal *
        mixedTerm N P α w s g c (diff z H) χ n (z.1,z.2.1) ∂intensity d α := by
  let K := fun u : Atom (Fin d → ℝ) × Path (Fin d → ℝ) =>
    mobius χ n u.2 * response N P α w s g c (diff u.1 H) n (u.1.1,u.1.2.1) u.2
  have hm : Measurable K := by
    refine ((hχ.measurable_mobius n).comp measurable_snd).mul ?_
    apply h.measurable_response (H:=fun u => diff u.1 H) n
      (measurable_fst.fst.prodMk measurable_fst.snd.fst) measurable_snd
    exact (hH.comp (measurable_snd.add
      (Measure.measurable_dirac.comp measurable_fst.fst))).sub (hH.comp measurable_snd)
  let f := fun z p => (link heat w s q z).toReal * K (z,p)
  have hi : Integrable (uncurry f) ((intensity d α).prod (raw (intensity d α) n)) :=
    h.integrable_link n q hq hm (four_pow_finite n (2*B))
      (fun z p hz => h.mixed_bound hN (diff_bound hb z) hχ n _ hz.le p)
  have he (p) : continuation N P α w s g c H χ n q p = ∫ z, f z p ∂intensity d α := by
    rw [continuation,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => mul_left_comm _ _ _)
  have hf (z) : (link heat w s q z).toReal * mixedTerm N P α w s g c (diff z H) χ n
      (z.1,z.2.1) = ∫ p, f z p ∂raw (intensity d α) n := by rw [mixedTerm,← integral_const_mul]
  rw [funext he]
  simp_rw [hf]
  exact ⟨hi.integral_prod_right,hi.integral_prod_left,(integral_integral_swap hi).symm⟩

lemma HeatData.mixedTerm_initial (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    mixedTerm N P α w s g c H χ 0 q - dualTerm N P α w s g H χ 0 q =
      ∫ z, (link heat w s q z).toReal *
        mixedTerm N P α w s g c (diff z H) χ 0 (z.1,z.2.1) ∂intensity d α := by
  rw [mixedTerm_zero,dualTerm_zero,← response_zero q 0,h.response_initial hN hH hb q hq,
    mul_add,← mul_assoc,add_sub_cancel_left,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [response_zero,mixedTerm_zero,mul_left_comm]

lemma HeatData.mixedTerm_succ (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (fun z => (link heat w s q z).toReal *
      (mixedTerm N P α w s g c (diff z H) (after χ z) n (z.1,z.2.1) -
        mixedTerm N P α w s g c (diff z H) χ n (z.1,z.2.1))) (intensity d α) ∧
    mixedTerm N P α w s g c H χ (n+1) q -
      (∫ z, (link heat w s q z).toReal *
        mixedTerm N P α w s g c (diff z H) χ (n+1) (z.1,z.2.1) ∂intensity d α) =
      ∫ z, (link heat w s q z).toReal *
        (mixedTerm N P α w s g c (diff z H) (after χ z) n (z.1,z.2.1) -
          mixedTerm N P α w s g c (diff z H) χ n (z.1,z.2.1)) ∂intensity d α := by
  obtain ⟨hi,_,he⟩ := h.continuation_fubini hN hH hb hχ (n+1) q hq
  have hj := h.integrable_mixed hN hH hb hχ (n+1) q hq
  rw [← he,mixedTerm,← integral_sub hj hi]
  apply head_integral (hj.sub hi)
  intro z
  have hf (p) :
      mobius χ (n+1) (push z p) * response N P α w s g c H (n+1) q (push z p) -
        continuation N P α w s g c H χ (n+1) q (push z p) =
      (link heat w s q z).toReal *
        (mobius (after χ z) n p * response N P α w s g c (diff z H) n (z.1,z.2.1) p -
          mobius χ n p * response N P α w s g c (diff z H) n (z.1,z.2.1) p) := by
    rw [h.response_latest hN hH hb,continuation,NonlinearEW.Positive.push_zero,
      NonlinearEW.Positive.rest_push,mobius_succ]
    ring
  simp only [Pi.sub_apply,hf,integral_const_mul]
  by_cases hz : s < z.1
  · rw [integral_sub
      (h.integrable_mixed hN (measurable_diff hH z) (diff_bound hb z) (hχ.after z) n _ hz.le)
      (h.integrable_mixed hN (measurable_diff hH z) (diff_bound hb z) hχ n _ hz.le)]
    rfl
  · simp [link,hz]

end NonlinearEW.Ordered
