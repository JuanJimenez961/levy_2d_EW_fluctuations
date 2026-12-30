import NonlinearEW.OrderedFirst
import StablePAM.Noise.CompensatedCompletion

/-!
# The bilinear one-step isometry

Polarization on the common L¹ and L² domain gives an identity for two
different predictable fields. Neither boundedness nor support of finite
intensity is assumed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] {μ : Measure (Atom X)}
open StablePAM.CompensatedCompletion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {G H : Atom X → Env X → ℝ}

def observed (N : Kernel Ω (Atom X)) (G : Atom X → Env X → ℝ) (v : Atom X × Ω) : ℝ :=
  G v.1 (N v.2)

structure PredictableDomain (N : Kernel Ω (Atom X)) (P : Measure Ω) (μ : Measure (Atom X))
    (G : Atom X → Env X → ℝ) : Prop where
  meas : Measurable (uncurry G)
  pred : IsPredictableFun G
  first : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P) ≠ ∞
  second : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ (2:ℕ) ∂μ ∂P) ≠ ∞

namespace PredictableDomain

omit [IsSFiniteKernel N] in
theorem domain (h : PredictableDomain N P μ G) : Domain (μ.prod P) (observed N G) := by
  have hm : Measurable (observed N G) := measurable_comp_kernel h.meas
  refine Domain.of_moments hm ?_ ?_
  · rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
    exact h.first
  · rw [lintegral_prod_symm _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
    exact h.second

omit [IsSFiniteKernel N] in
theorem of_domain (hm : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (h : Domain (μ.prod P) (observed N G)) : PredictableDomain N P μ G := by
  refine ⟨hm,hp,?_,?_⟩
  · have he := h.first
    rw [lintegral_prod_symm _ h.meas.eNorm.aemeasurable] at he
    exact he
  · have he := h.second
    rw [lintegral_prod_symm _ (h.meas.eNorm.pow_const (2:ℕ)).aemeasurable] at he
    exact he

omit [IsSFiniteKernel N] in
theorem add (hg : PredictableDomain N P μ G) (hh : PredictableDomain N P μ H) :
    PredictableDomain N P μ (fun z m => G z m + H z m) :=
  of_domain (hg.meas.add hh.meas) (fun z x m h => by rw [hg.pred z x m h,hh.pred z x m h])
    (hg.domain.add hh.domain)

theorem one_step (hN : SatisfiesMecke N P μ) (hg : PredictableDomain N P μ G) :
    Domain P (fun ω => compInt G μ (N ω)) ∧
    (∫⁻ ω, ‖compInt G μ (N ω)‖ₑ ^ (2:ℕ) ∂P) = ∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ (2:ℕ) ∂μ ∂P ∧
    (∫ ω, (compInt G μ (N ω))^2 ∂P) = ∫ v, (observed N G v)^2 ∂μ.prod P := by
  have hM := meckeOn_of_satisfiesMecke hN univ
  obtain ⟨J,hJ,hj⟩ := exists_isometry hM hg.meas hg.pred hg.second
  have he := IsCompensatedLpIntegral.ae_eq_compInt hM hg.meas hg.pred (by norm_num) hJ hg.first
  have h₂ := (lintegral_congr_ae (he.symm.mono fun _ h =>
    congrArg (fun x : ℝ => ‖x‖ₑ ^ (2:ℕ)) h)).trans hj
  refine ⟨Domain.of_moments (measurable_compInt_kernel N hg.meas)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hg.first)
      (lintegral_compInt_le hM hg.meas (by simp) hg.pred)) (h₂.trans_ne hg.second),h₂,?_⟩
  refine (integral_congr_ae (he.symm.mono fun _ h =>
    congrArg (fun x : ℝ => x^2) h)).trans ((hJ.isometry hM hg.meas hg.pred hg.second).trans ?_)
  exact (integral_prod_symm _ ((memLp_two_iff_integrable_sq hg.domain.lp.aestronglyMeasurable).mp
    hg.domain.lp)).symm

theorem add_ae (hN : SatisfiesMecke N P μ) (hg : PredictableDomain N P μ G)
    (hh : PredictableDomain N P μ H) :
    ∀ᵐ ω ∂P, compInt (fun z m => G z m + H z m) μ (N ω) =
      compInt G μ (N ω) + compInt H μ (N ω) := by
  have hM := meckeOn_of_satisfiesMecke hN univ
  filter_upwards [ae_integrable_of_mecke hM hg.meas (by simp) hg.pred hg.first,
    ae_integrable_of_mecke hM hh.meas (by simp) hh.pred hh.first] with ω h₁ h₂
  exact compInt_add h₁.1 h₂.1 h₁.2 h₂.2

private lemma expand_square {A : Type*} [MeasurableSpace A] {ν : Measure A} {f g : A → ℝ}
    (hf : Domain ν f) (hg : Domain ν g) :
    (∫ a, (f a + g a)^2 ∂ν) =
      (∫ a, (f a)^2 ∂ν) + (∫ a, (g a)^2 ∂ν) + 2 * ∫ a, f a * g a ∂ν := by
  have h₁ := (memLp_two_iff_integrable_sq hf.lp.aestronglyMeasurable).mp hf.lp
  have h₂ := (memLp_two_iff_integrable_sq hg.lp.aestronglyMeasurable).mp hg.lp
  have h₃ := (hf.integrable_mul hg).const_mul 2
  have hsum : Integrable (fun a => f a ^ 2 + g a ^ 2) ν := h₁.add h₂
  rw [← integral_add h₁ h₂,← integral_const_mul,← integral_add hsum h₃]
  apply integral_congr_ae
  filter_upwards with a
  ring

theorem bilinear (hN : SatisfiesMecke N P μ) (hg : PredictableDomain N P μ G)
    (hh : PredictableDomain N P μ H) :
    (∫ ω, compInt G μ (N ω) * compInt H μ (N ω) ∂P) =
      ∫ z, ∫ ω, G z (N ω) * H z (N ω) ∂P ∂μ := by
  obtain ⟨h₁,_,he₁⟩ := hg.one_step hN
  obtain ⟨h₂,_,he₂⟩ := hh.one_step hN
  have he := ((hg.add hh).one_step hN).2.2
  have hadd := (integral_congr_ae ((hg.add_ae hN hh).mono fun _ h =>
    congrArg (fun x : ℝ => x^2) h.symm)).trans he
  have hs := ((expand_square h₁ h₂).symm.trans hadd).trans (expand_square hg.domain hh.domain)
  rw [he₁,he₂] at hs
  have hp := (mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)).mp (add_left_cancel hs)
  exact hp.trans (integral_prod _ (hg.domain.integrable_mul hh.domain))

end PredictableDomain
end NonlinearEW.Ordered
