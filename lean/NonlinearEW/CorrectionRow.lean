import NonlinearEW.CorrectionFirst

/-! Second moments and uniform integrability of the inserted terms. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

lemma second_int {X : Ω → ℝ} (hm : Measurable X)
    {R : ℝ} (he : energy P X ≤ ENNReal.ofReal R) :
    MemLp X 2 P ∧ (∫ ω, |X ω| ∂P) ≤ √(max R 0) := by
  have hs := energy_mem hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  refine ⟨hs,Real.le_sqrt_of_sq_le ?_⟩
  have h₀ : (∫ ω, X ω ^ 2 ∂P) ≤ max R 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hs.integrable_sq.aestronglyMeasurable]
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal'] at h'
    simpa only [energy,Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using h'
  let m := ∫ ω, |X ω| ∂P
  have hi := (hs.integrable (by norm_num)).abs
  have h : 0 ≤ ∫ ω, (X ω ^ 2 - (2*m)* |X ω|) + m^2 ∂P :=
    integral_nonneg fun ω => by change (0:ℝ) ≤ _; nlinarith only [sq_nonneg (|X ω|-m),sq_abs (X ω)]
  erw [integral_add (hs.integrable_sq.sub (hi.const_mul (2*m))) (integrable_const _),
    integral_sub hs.integrable_sq (hi.const_mul (2*m)),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  unfold m at h
  linarith only [h,h₀]

lemma single_abs {R : ℝ} (hN : SatisfiesMecke N P (intensity 2 α))
    (hm : Measurable f) (hi : Integrable f (intensity 2 α))
    (he : energy (intensity 2 α) f ≤ ENNReal.ofReal R) :
    (∫ ω, |single α f (N ω)| ∂P) ≤ √(max R 0) :=
  (second_int (single_meas α hm) ((single_energy hN
    ⟨hm,hi,energy_mem hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)⟩).trans_le he)).2

section
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
  (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
  (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)

def rms (M α β : ℝ) := √(max (kernelCost D M * cost α β (mid α) D.t) 0)

include hN hα h₂ hβ ha hb hM hlim hδ hd hmax in
lemma double_abs :
    MemLp (fun ω => double α (kept D α β a b δ) (N ω)) 2 P ∧
    (∫ ω, |double α (kept D α β a b δ) (N ω)| ∂P) ≤ rms D M α β := by
  have hk := kept_pair D hα h₂ hβ ha hb δ
  have he := kept_energy D hα h₂ hβ ha hb hM hlim hδ hd hmax
  exact second_int (double_meas α hk.meas)
    ((double_square hN hk (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)).trans_le he)

include hN hα h₂ hβ ha hb hM hlim hδ hd hmax in
lemma row_ok :
    ∃ C, (∀ᵐ z ∂intensity 2 α, RowOK P N α (kept D α β a b δ) C z) ∧
      ∀ z y, |kept D α β a b δ z y| ≤ C := by
  let L := kept D α β a b δ
  let R := √(max (sideCost D M * cost α β (mid α) D.t) 0)
  refine ⟨max (R+R) (D.bound * δ),?_,fun z y =>
    (kept_bound D hα h₂ hβ ha.le b hδ z y).trans (le_max_right _ _)⟩
  have hl := kept_pair D hα h₂ hβ ha hb δ
  filter_upwards [hl.integ.prod_right_ae,hl.integ.prod_left_ae] with z hr hc
  have hu := kept_sides D hα h₂ hβ ha hb hM hlim hδ hd hmax z
  have h₁ := single_int hN (hl.row z) hr
  have h₂' := single_int hN (hl.col z) hc
  refine ⟨h₁.add h₂',?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (h₁.abs.add h₂'.abs) (ae_of_all _ fun _ => abs_add_le _ _)).trans ?_
  rw [integral_add' h₁.abs h₂'.abs]
  exact le_max_of_le_left (add_le_add (single_abs hN (hl.row z) hr hu.1)
    (single_abs hN (hl.col z) hc hu.2))
end

end NonlinearEW.Sharp.Correction
