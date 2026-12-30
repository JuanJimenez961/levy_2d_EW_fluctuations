import NonlinearEW.ExpansionOrder

/-! The error is bounded by a constant times g times the sum of √g and the fourth root of 2−α. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)

def gap (α : ℝ) := Real.sqrt (Real.sqrt (2-α))
def step (α β : ℝ) := Real.sqrt (g α (strength α β)) + gap α
def ceiling (α M : ℝ) := M * Stein.cutoff α

include h₂ in
lemma gap_fourth : gap α = (2-α)^((1:ℝ)/4) := by
  simp only [gap,Real.sqrt_eq_rpow,← Real.rpow_mul (sub_pos.mpr h₂).le]
  norm_num

include h₂ in
lemma gap_pos : 0 < gap α := by unfold gap; positivity [sub_pos.mpr h₂]

include hα h₂ in
lemma gap_bound : gap α ≤ 1 ∧ 2-α ≤ gap α ^ 2 := by
  have hh := sub_pos.mpr h₂
  unfold gap
  rw [Real.sqrt_le_one, Real.sqrt_le_one,Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine ⟨by linarith,?_⟩
  nlinarith [Real.sq_sqrt hh.le,Real.sqrt_nonneg (2-α),mul_pos hh (sub_pos.mpr hα)]

lemma gap_le (α β : ℝ) : gap α ≤ step α β := le_add_of_nonneg_left (Real.sqrt_nonneg _)

include h₂ in
lemma step_pos (β : ℝ) : 0 < step α β := (gap_pos h₂).trans_le (gap_le α β)

def rowError (P : Measure Ω) (N : Kernel Ω Z) (α β M : ℝ) (f d e : ℝ → ℝ) :=
  discrepancy D P N α β (ceiling α M) (gap α) f d e

def prefactor (M C : ℝ) := |bandError D M C 1 1 (4/Real.pi+1) 1|

include hN hα h₂ hβ hM in
theorem row_bound (hc : cost α β (mid α) D.t ≤ 1/4)
    (hc' : cost α β (mid α) D.t ≤ (4/Real.pi+1) * g α (strength α β))
    (hm : M * fluctScale α β ≤ 1) (ht : step α β ≤ 1)
    {f d e k : ℝ → ℝ} (h : Smooth f d e C) (hf : ∀ x, |f x| ≤ C) (h' : Smooth d e k C) :
    |rowError D P N α β M f d e| ≤
      prefactor D M C * step α β * g α (strength α β) := by
  have h₀ := zero_lt_one.trans_le hM
  have hg := g_pos h₂ (strength_pos hα hβ)
  have hs := (le_mul_of_one_le_left (fluctScale_pos hα h₂ hβ).le hM).trans hm
  have he := fixed_estimate D hN hα h₂ hβ hM le_rfl (gap_pos h₂) (gap_bound hα h₂).1
    (Sharp.ceiling_le hα h₂ hβ hm) (mul_pos h₀ (cutoff_pos hα h₂)) hc (step_pos h₂ β) ht h hf h'
  have hsq : g α (strength α β) ≤ step α β ^ 2 :=
    (Real.sq_sqrt hg.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_add_of_nonneg_right (gap_pos h₂).le) _)
  have hη := (scale_sq hα h₂ hβ hs).trans (mul_le_mul_of_nonneg_left (gap_bound hα h₂).2 hg.le)
  have hw := cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le
  refine (mul_le_mul_iff_right₀ (step_pos h₂ β)).mp ?_
  refine (he.trans (band_order D h₀.le h.nn (gap_pos h₂) (gap_le α β) ht
    hg.le hsq hw hc' hη)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (sq_nonneg _) hg.le)).trans_eq
    (by unfold prefactor;ring)

end NonlinearEW.Sharp.Expansion
