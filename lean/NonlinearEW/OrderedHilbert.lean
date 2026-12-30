import NonlinearEW.OrderedIsometry
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import NonlinearEW.OrderedLinear

/-!
# The ordered integral as a linear isometry on all of L²

Start on measurable L¹ ∩ L² kernels. The range of their canonical map to
L² contains every square-integrable simple function. Completion thus
extends the actual pathwise integral and preserves orthogonality between
distinct orders.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}

section
variable {A : Type*} [MeasurableSpace A] {ν : Measure A}

/-- The common domain before identifying almost everywhere equal functions. -/
def kernels (ν : Measure A) : Submodule ℝ (A → ℝ) where
  carrier := {F | Domain ν F}
  add_mem' := fun {_ _} hf hg => Domain.add hf hg
  zero_mem' := ⟨measurable_const,integrable_zero _ _ _,MemLp.zero⟩
  smul_mem' := fun c _ h => ⟨h.meas.const_smul c,h.int.smul c,h.lp.const_smul c⟩

lemma kernels_domain (f : kernels ν) : Domain ν f.val := f.property

def inclusion (ν : Measure A) : kernels ν →ₗ[ℝ] Lp ℝ 2 ν where
  toFun f := (kernels_domain f).lp.toLp _
  map_add' f g := MemLp.toLp_add (kernels_domain f).lp (kernels_domain g).lp
  map_smul' c f := MemLp.toLp_const_smul c (kernels_domain f).lp

theorem inclusion_dense (ν : Measure A) : DenseRange (inclusion ν) := by
  have hd : DenseRange (fun f : Lp.simpleFunc ℝ 2 ν => (f.val : Lp ℝ 2 ν)) :=
    Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top
  refine Dense.mono ?_ hd
  rintro _ ⟨f,rfl⟩
  have h : Domain ν (Lp.simpleFunc.toSimpleFunc f) :=
    ⟨Lp.simpleFunc.measurable f,
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp
        (Lp.simpleFunc.memLp f),Lp.simpleFunc.memLp f⟩
  refine ⟨⟨_,h⟩,Lp.ext ?_⟩
  exact h.lp.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f)

theorem inner_eq_integral (f g : Lp ℝ 2 ν) :
    ⟪f,g⟫ = ∫ x, f x * g x ∂ν := by
  simp only [L2.inner_def,Real.inner_apply]

theorem inner_toLp {f g : A → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂ν := by
  rw [inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with a h₁ h₂
  rw [h₁,h₂]

end

/-- The linear map on unquotiented, integrable square-integrable kernels. -/
def onDomain (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ) :
    kernels (simplex μ k t) →ₗ[ℝ] Lp ℝ 2 P where
  toFun f := (I_domain hN (kernels_domain f)).lp.toLp _
  map_add' f g := by
    have hf := kernels_domain f
    have hg := kernels_domain g
    exact (MemLp.toLp_congr (I_domain hN (hf.add hg)).lp
      ((I_domain hN hf).lp.add (I_domain hN hg).lp)
      (I_add hN hf.meas hg.meas hf.int hg.int)).trans
      (MemLp.toLp_add (I_domain hN hf).lp (I_domain hN hg).lp)
  map_smul' c f := by
    have hf := kernels_domain f
    exact (MemLp.toLp_congr (I_domain hN (kernels_domain (c • f))).lp
      ((I_domain hN hf).lp.const_smul c) (ae_of_all _ fun ω =>
        I_const_mul μ k t f.val c (N ω))).trans
      (MemLp.toLp_const_smul c (I_domain hN hf).lp)

theorem onDomain_inner (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ)
    (f g : kernels (simplex μ k t)) :
    ⟪onDomain hN k t f,onDomain hN k t g⟫ =
      ⟪inclusion (simplex μ k t) f,inclusion (simplex μ k t) g⟫ :=
  (inner_toLp (I_domain hN (kernels_domain f)).lp (I_domain hN (kernels_domain g)).lp).trans
    ((covariance hN (kernels_domain f) (kernels_domain g)).trans
      (inner_toLp (kernels_domain f).lp (kernels_domain g).lp).symm)

theorem onDomain_norm (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ)
    (f : kernels (simplex μ k t)) :
    ‖onDomain hN k t f‖ = ‖inclusion (simplex μ k t) f‖ := by
  have h := onDomain_inner hN k t f f
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The compensated ordered integral of an arbitrary square-integrable kernel. -/
def integralL2 (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ) :
    Lp ℝ 2 (simplex μ k t) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (onDomain hN k t).extendOfIsometry (inclusion_dense _) (onDomain_norm hN k t)

theorem integralL2_eq (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ k t) F) :
    integralL2 hN k t (hf.lp.toLp F) = (I_domain hN hf).lp.toLp _ :=
  LinearMap.extendOfIsometry_eq (onDomain hN k t) (inclusion_dense _) (onDomain_norm hN k t) ⟨F,hf⟩

theorem integralL2_ae (hN : SatisfiesMecke N P μ) (hf : Domain (simplex μ k t) F) :
    ⇑(integralL2 hN k t (hf.lp.toLp F)) =ᵐ[P] fun ω => I μ k t F (N ω) := by
  rw [integralL2_eq hN hf]
  exact (I_domain hN hf).lp.coeFn_toLp

theorem integralL2_unique (hN : SatisfiesMecke N P μ)
    (J : Lp ℝ 2 (simplex μ k t) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (h : ∀ (F : Path X → ℝ) (hf : Domain (simplex μ k t) F),
      ⇑(J (hf.lp.toLp F)) =ᵐ[P] fun ω => I μ k t F (N ω)) :
    integralL2 hN k t = J := by
  apply LinearMap.extendOfIsometry_unique
  apply LinearMap.ext
  intro f
  exact Lp.ext ((h f.val (kernels_domain f)).trans
    (I_domain hN (kernels_domain f)).lp.coeFn_toLp.symm)

theorem integralL2_isometry (hN : SatisfiesMecke N P μ) (f : Lp ℝ 2 (simplex μ k t)) :
    (∫ ω, (integralL2 hN k t f ω)^2 ∂P) = ∫ p, (f p)^2 ∂simplex μ k t := by
  simp only [sq,← inner_eq_integral,LinearIsometry.inner_map_map]

theorem integralL2_orthogonal (hN : SatisfiesMecke N P μ) (hne : k ≠ l)
    (f : Lp ℝ 2 (simplex μ k t)) (g : Lp ℝ 2 (simplex μ l t)) :
    ⟪integralL2 hN k t f,integralL2 hN l t g⟫ = 0 := by
  induction f using (inclusion_dense _).induction_on with
  | hp => exact isClosed_eq ((integralL2 hN k t).continuous.inner continuous_const) continuous_const
  | ih f =>
    induction g using (inclusion_dense _).induction_on with
    | hp => exact isClosed_eq (continuous_const.inner (integralL2 hN l t).continuous) continuous_const
    | ih g =>
      have hf := kernels_domain f
      have hg := kernels_domain g
      change ⟪integralL2 hN k t (hf.lp.toLp _),integralL2 hN l t (hg.lp.toLp _)⟫ = 0
      rw [integralL2_eq hN hf,integralL2_eq hN hg,inner_toLp]
      exact orthogonal hN hne hf hg

end NonlinearEW.Ordered
