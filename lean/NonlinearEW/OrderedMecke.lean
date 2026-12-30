import NonlinearEW.OrderedFirst
import NonlinearEW.OrderedDifference
import StablePAM.Comparison.CovarianceMecke

/-!
# Multivariate Mecke duality for ordered compensated integrals

The pairing with any bounded measurable configuration observable is
integration of its expected iterated add-one difference. Only the first
absolute moment of the deterministic kernel is needed.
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
variable {H : Env X → ℝ} {B : ℝ}

def expectedD (N : Kernel Ω (Atom X)) (P : Measure Ω) (H : Env X → ℝ)
    (J : Finset ℕ) (p : Path X) := ∫ ω, D H J p (N ω) ∂P

omit [Zero X] [IsSFiniteKernel N] in
lemma measurable_expectedD (hH : Measurable H) (J : Finset ℕ) :
    Measurable (expectedD N P H J) := by
  have hk : Measurable (fun v : Path X × Ω => (v.1,N v.2)) :=
    measurable_fst.prodMk (N.measurable.comp measurable_snd)
  have hm := (measurable_D hH J).comp hk
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable

omit [Zero X] [IsSFiniteKernel N] in
lemma expectedD_bound (hH : ∀ m, |H m| ≤ B) (J : Finset ℕ) (p : Path X) :
    |expectedD N P H J p| ≤ 2^J.card * B := by
  have h := norm_integral_le_of_norm_le_const (μ:=P) (f:=fun ω => D H J p (N ω))
    (C:=2^J.card * B) (ae_of_all _ fun ω => D_bound hH J p (N ω))
  simpa only [expectedD,Real.norm_eq_abs,probReal_univ,mul_one] using h

omit [Zero X] [IsSFiniteKernel N] in
lemma integrable_mul_expectedD (hH : Measurable H) (hB : ∀ m, |H m| ≤ B)
    {ν : Measure (Path X)} (hi : Integrable F ν) (J : Finset ℕ) :
    Integrable (fun p => F p * expectedD N P H J p) ν := by
  refine (hi.norm.mul_const (2^J.card * B)).mono'
    (hi.aestronglyMeasurable.mul (measurable_expectedD hH J).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (expectedD_bound hB J p) (norm_nonneg _)

theorem duality (hN : SatisfiesMecke N P μ) (hF : Measurable F)
    (hi : Integrable F (simplex μ k t)) (hH : Measurable H) (hB : ∀ m, |H m| ≤ B) :
    (∫ ω, I μ k t F (N ω) * H (N ω) ∂P) =
      ∫ p, F p * expectedD N P H (Finset.range k) p ∂simplex μ k t := by
  induction k generalizing t F H B with
  | zero =>
    have hm : Measurable (fun p => F p * expectedD N P H (Finset.range 0) p) :=
      hF.mul (measurable_expectedD hH _)
    rw [simplex_zero,integral_dirac' _ _ hm.stronglyMeasurable]
    simp only [Finset.range_zero,D_empty,expectedD,I_zero,integral_const_mul]
  | succ k ih =>
    have he : (∫ ω, I μ (k+1) t F (N ω) * H (N ω) ∂P) =
        ∫ ω, compInt (step μ k t F) μ (N ω) * H (N ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [I_succ_ae hN k t F] with ω hw
      rw [hw]
    have hd : Measurable (fun v : Atom X × Ω => H (N v.2 + Measure.dirac v.1)) :=
      hH.comp ((N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst))
    have hm : Measurable (fun p => F p * expectedD N P H (Finset.range (k+1)) p) :=
      hF.mul (measurable_expectedD hH _)
    rw [he,compInt_mul_observable hN (measurable_step hF) predictable_step
      (step_finite hN hF hi) H (hH.comp N.measurable) hd hB,
      integral_simplex_step hm (integrable_mul_expectedD hH hB hi _)]
    let g (z : Atom X) := ∫ ω, step μ k t F z (N ω) * diff z H (N ω) ∂P
    have hz (z : Atom X) (hz : z ∉ past t) : g z = 0 := by
      simp only [g,step_not_lt (show ¬z.1 < t from hz),zero_mul,integral_zero]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=μ) hz).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (past_meas t),integrable_slice hF hi] with z hzt hi'
    have he' := ih (measurable_slice hF z) hi' (measurable_diff hH z) (diff_bound hB z)
    simp only [g,step_lt (show z.1 < t from hzt),slice,expectedD,D_succ] at he' ⊢
    exact he'

end NonlinearEW.Ordered
