import NonlinearEW.SteinCost

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {μ : Measure (Atom (Fin d → ℝ))}
  [SigmaFinite μ] {q : Atom (Fin d → ℝ) → ℝ} {Y : Ω → ℝ} {C α l : ℝ}

variable {M : ℝ}

def linearCost (B : Test d) (M : ℝ) :=
  factor B.variance * (M * (B.variance:ℝ) + 4 * (∫ t, |B.val t|))

theorem simplified (B : Test d) (hM : 0≤M) (hv : 0<B.variance)
    (ha : 3/2≤α) (h₂ : α<2) : bound B M α ≤ linearCost B M * (2-α) := by
  have ht := sub_pos.mpr h₂
  have h₀ : 0≤∫ t, |B.val t| := integral_nonneg fun _ => abs_nonneg _
  have h₁ : (2-α)/(3-α) ≤ 2-α := div_le_self ht.le (by linarith)
  have h₂' : (2-α)/(α-1) ≤ 2*(2-α) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold bound linearCost
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (factor_pos hv).le
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
    (NNReal.coe_nonneg _)) hM) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      h₂' h₀) (show (0:ℝ)≤2 by norm_num))).trans_eq ?_
  ring

theorem compared (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 3/2≤α) (h₂ : α<2) (hM : ∀ t, |B.val t| ≤ M) (hv : 0<B.variance)
    {X : Ω → ℝ} (hX : IsIntegral B α N P X) (hY : Measurable Y) (iY : Integrable Y P)
    (he : ∫ ω, |Y ω-X ω| ∂P ≤ C) :
    wassersteinOne (P.map Y) (gaussianReal 0 B.variance) ≤
      ENNReal.ofReal (C + linearCost B M * (2-α)) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hi' : Integrable (fun x => x) (P.map Y) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hY.aemeasurable).mpr iY
  apply wassersteinOne_le_of_lipschitz hi' (gaussian_int _)
  intro f hf
  rw [integral_map hY.aemeasurable hf.continuous.aestronglyMeasurable]
  apply (abs_sub_le _ (∫ ω, f (X ω) ∂P) _).trans
  apply add_le_add _ ((integral_bound B hN (by linarith : 1<α) h₂ hM hv hX hf).trans
    (simplified B ((abs_nonneg _).trans (hM 0)) hv ha h₂))
  rw [← integral_sub (lip_int hf iY) (lip_int hf hX.int)]
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono ((lip_int hf iY).sub (lip_int hf hX.int)).abs (iY.sub hX.int).abs
    (fun ω => lip hf (Y ω) (X ω))).trans he

/-- A sharp two-sided Wasserstein estimate for the linear stable integral. -/
theorem linear (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 3/2≤α) (h₂ : α<2) (hM : ∀ t, |B.val t| ≤ M) (hv : 0<B.variance)
    (hY : IsIntegral B α N P Y) :
    ENNReal.ofReal (gaussianGap B.variance * (2-α)) ≤
      wassersteinOne (P.map Y) (gaussianReal 0 B.variance) ∧
    wassersteinOne (P.map Y) (gaussianReal 0 B.variance) ≤
      ENNReal.ofReal (linearCost B M * (2-α)) := by
  have hl := integral_wasserstein_lower B (by linarith) h₂ B.variance hN hY
  have hu := compared B hN ha h₂ hM hv hY hY.meas hY.int (C:=0) (by simp)
  exact ⟨hl,by simpa using hu⟩
end Stein
end NonlinearEW
