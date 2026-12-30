import NonlinearEW.PositiveMixedMoment

/-!
# Integrating a mixed fourth moment over two copies of a parameter

This keeps the square outside the parameter integral. It lets the
ordered-kernel recursion integrate one coordinate into the parameter
space without paying a loss depending on the order.
-/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {L : A → Input d}

section Pair
variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [SFinite ρ]
    {f g : D → A → ℝ≥0∞}

def pair (ρ : Measure D) (f g : D → A → ℝ≥0∞) (a : A × A) :=
  ∫⁻ u, f u a.1 * g u a.2 ∂ρ

theorem pair_meas (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g)) :
    Measurable (pair ρ f g) := by
  let H (v : (A × A) × D) := f v.2 v.1.1 * g v.2 v.1.2
  have hm : Measurable H :=
    (hf.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hg.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.lintegral_prod_right'

theorem pair_sum (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g)) :
    (∫⁻ a, pair ρ f g a ∂ν.prod ν) =
      ∫⁻ u, (∫⁻ a, f u a ∂ν) * (∫⁻ a, g u a ∂ν) ∂ρ := by
  have hm : Measurable fun v : (A × A) × D => f v.2 v.1.1 * g v.2 v.1.2 :=
    (hf.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hg.comp (measurable_snd.prodMk measurable_fst.snd))
  unfold pair
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u => ?_
  have h₁ : Measurable (f u) := hf.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (g u) := hg.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const_mul _ h₂,lintegral_mul_const _ h₁]

end Pair

def Joint (L : A → Input d) :=
  Measurable fun v : A × Jump d × Env d => L v.1 v.2.1 v.2.2

def out (α : ℝ) (L : A → Input d) (N : Kernel Ω (Jump d)) (ω : Ω) (a : A) :=
  ‖compInt (L a) (intensity d α) (N ω)‖ₑ ^ 2

def row (α : ℝ) (L : A → Input d) (N : Kernel Ω (Jump d)) (ω : Ω) (a : A) :=
  size α (L a) (N ω)

def cell (L : A → Input d) (N : Kernel Ω (Jump d)) (v : Ω × Jump d) (a : A) :=
  ‖L a v.2 (N v.1)‖ₑ ^ 2

theorem Joint.section_meas (h : Joint L) (a : A) : Measurable (uncurry (L a)) :=
  h.comp (measurable_const.prodMk measurable_id)

theorem Joint.comp_meas (h : Joint L) (α : ℝ) (N : Kernel Ω (Jump d)) [IsSFiniteKernel N] :
    Measurable fun v : Ω × A => compInt (L v.2) (intensity d α) (N v.1) := by
  let K : Kernel (Ω × A) (Jump d) := N.comap Prod.fst measurable_fst
  have hm : Measurable fun v : (Ω × A) × Jump d => L v.1.2 v.2 (N v.1.1) :=
    h.comp (measurable_fst.snd.prodMk
      (measurable_snd.prodMk (N.measurable.comp measurable_fst.fst)))
  have h₁ := hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have h₂ := hm.stronglyMeasurable.integral_prod_right' (ν := intensity d α)
  exact h₁.measurable.sub h₂.measurable

theorem Joint.out_meas (h : Joint L) (α : ℝ) (N : Kernel Ω (Jump d)) [IsSFiniteKernel N] :
    Measurable (uncurry (out α L N)) := (h.comp_meas α N).eNorm.pow_const _

theorem Joint.row_meas (h : Joint L) (α : ℝ) (N : Kernel Ω (Jump d)) :
    Measurable (uncurry (row α L N)) := by
  have hm : Measurable fun v : (Ω × A) × Jump d => L v.1.2 v.2 (N v.1.1) :=
    h.comp (measurable_fst.snd.prodMk
      (measurable_snd.prodMk (N.measurable.comp measurable_fst.fst)))
  exact (hm.eNorm.pow_const (2:ℕ)).lintegral_prod_right'

theorem Joint.cell_meas (h : Joint L) (N : Kernel Ω (Jump d)) :
    Measurable (uncurry (cell L N)) := by
  have hm : Measurable fun v : (Ω × Jump d) × A => L v.2 v.1.2 (N v.1.1) :=
    h.comp (measurable_snd.prodMk
      (measurable_fst.snd.prodMk (N.measurable.comp measurable_fst.fst)))
  exact hm.eNorm.pow_const _

theorem total_mixed (hN : SatisfiesMecke N P (intensity d α)) (ν : Measure A) [SFinite ν]
    {S : Set (Jump d)} {B : ℝ} (h : Joint L) (hb : ∀ a, BoundedField α S B (L a)) :
    (∫⁻ ω, (∫⁻ a, out α L N ω a ∂ν)^2 ∂P) ≤
    4 * (2 * (∫⁻ ω, (∫⁻ a, out α L N ω a ∂ν) * (∫⁻ a, row α L N ω a ∂ν) ∂P) +
      (∫⁻ v, (∫⁻ a, cell L N v a ∂ν)^2 ∂P.prod (intensity d α)) +
      (∫⁻ ω, (∫⁻ a, row α L N ω a ∂ν)^2 ∂P)) := by
  let μ := intensity d α
  let X := out α L N
  let U := row α L N
  let V := cell L N
  have hx : Measurable (uncurry X) := h.out_meas α N
  have hu : Measurable (uncurry U) := h.row_meas α N
  have hv : Measurable (uncurry V) := h.cell_meas N
  have h₁ := pair_meas (ρ := P) hu hx
  have h₂ := pair_meas (ρ := P) hx hu
  have h₃ := pair_meas (ρ := P.prod μ) hv hv
  have hc (a : A) : Measurable (fun v => V v a) := hv.comp (measurable_id.prodMk measurable_const)
  have hp (a : A × A) : pair P X X a ≤ 4 * (pair P U X a + pair P X U a +
        pair (P.prod μ) V V a + pair P U U a) := by
    have he : pair P U X a = ∫⁻ ω, X ω a.2 * U ω a.1 ∂P :=
      lintegral_congr fun _ => mul_comm _ _
    have he' : pair (P.prod μ) V V a =
        ∫⁻ ω, ∫⁻ z, V (ω,z) a.1 * V (ω,z) a.2 ∂μ ∂P :=
      lintegral_prod _ ((hc a.1).mul (hc a.2)).aemeasurable
    rw [he,he']
    exact mixed hN (hb a.1) (hb a.2)
  have hs := lintegral_mono (μ := ν.prod ν) hp
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_add_left (show Measurable (fun a => pair P U X a + pair P X U a +
      pair (P.prod μ) V V a) from (h₁.add h₂).add h₃),
    lintegral_add_left (show Measurable (fun a => pair P U X a + pair P X U a) from h₁.add h₂),
    lintegral_add_left h₁,
    pair_sum hx hx,pair_sum hu hx,pair_sum hx hu,pair_sum hv hv,pair_sum hu hu] at hs
  simp only [sq,two_mul]
  have he (ω : Ω) : (∫⁻ a, U ω a ∂ν) * (∫⁻ a, X ω a ∂ν) =
      (∫⁻ a, X ω a ∂ν) * (∫⁻ a, U ω a ∂ν) := mul_comm _ _
  simp_rw [he] at hs
  exact hs

end NonlinearEW.Positive.Moment
