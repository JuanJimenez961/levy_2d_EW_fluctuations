import NonlinearEW.OrderedRecursion

/-!
# Telescoping comparison with a factorial remainder

The discrepancy through order n satisfies a single recursion. It loses
one order at each step, so the L¹ cost is controlled by the (n+1)st
heat mass with an exponential weight. No convergence assumptions on
the mask beyond boundedness and measurability are used.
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
attribute [local irreducible] mixedTerm dualTerm

def discrepancy (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) (H : Env (Fin d → ℝ) → ℝ) (χ : ℕ → Path (Fin d → ℝ) → ℝ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) :=
  ∑ j ∈ range n, (mixedTerm N P α w s g c H χ j q - dualTerm N P α w s g H χ j q)

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
@[simp] lemma discrepancy_zero (q : ℝ × (Fin d → ℝ)) :
    discrepancy N P α w s g c H χ 0 q = 0 := by simp [discrepancy]

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma discrepancy_succ (n : ℕ) (q : ℝ × (Fin d → ℝ)) :
    discrepancy N P α w s g c H χ (n+1) q =
      discrepancy N P α w s g c H χ n q +
        (mixedTerm N P α w s g c H χ n q - dualTerm N P α w s g H χ n q) :=
  Finset.sum_range_succ _ _

private lemma combine_integrals {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f₀ f₁ f₂ f₃ r : A → ℝ} {e a u : ℝ}
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (he : e = ∫ z, f₀ z ∂μ)
    (ha : a - (∫ z, f₁ z ∂μ) = ∫ z, f₂ z ∂μ)
    (hu : u = ∫ z, f₃ z ∂μ)
    (hr : ∀ z, r z = f₀ z + f₁ z + f₂ z - f₃ z) :
    Integrable r μ ∧ e + (a-u) = ∫ z, r z ∂μ := by
  rw [funext hr]
  have j₁ : Integrable (fun z => f₀ z + f₁ z) μ := h₀.add h₁
  have j₂ : Integrable (fun z => f₀ z + f₁ z + f₂ z) μ := j₁.add h₂
  exact ⟨j₂.sub h₃, by
    rw [integral_sub j₂ h₃,integral_add j₁ h₂,integral_add h₀ h₁]
    linarith⟩

lemma HeatData.discrepancy_rec (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (fun z => (link heat w s q z).toReal *
      (discrepancy N P α w s g c (diff z H) (after χ z) n (z.1,z.2.1) +
        mixedTerm N P α w s g c (diff z H) χ n (z.1,z.2.1))) (intensity d α) ∧
    discrepancy N P α w s g c H χ (n+1) q =
      ∫ z, (link heat w s q z).toReal *
        (discrepancy N P α w s g c (diff z H) (after χ z) n (z.1,z.2.1) +
          mixedTerm N P α w s g c (diff z H) χ n (z.1,z.2.1)) ∂intensity d α := by
  induction n with
  | zero =>
    rw [discrepancy_succ]
    simp only [discrepancy_zero,zero_add]
    exact ⟨(h.continuation_fubini hN hH hb hχ 0 q hq).2.1,h.mixedTerm_initial hN hH hb q hq⟩
  | succ n ih =>
    have h₁ := (h.continuation_fubini hN hH hb hχ (n+1) q hq).2.1
    obtain ⟨h₂,ha⟩ := h.mixedTerm_succ hN hH hb hχ n q hq
    obtain ⟨h₃,hu⟩ := h.dualTerm_succ (N:=N) (P:=P) hH hb hχ n q hq
    rw [discrepancy_succ (n+1)]
    refine combine_integrals ih.1 h₁ h₂ h₃ ih.2 ha hu ?_
    intro z
    rw [discrepancy_succ]
    ring

lemma HeatData.link_timeMass (h : HeatData α w s g c)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) :
    (∫⁻ z, link heat w s q z * (timeMass s c n z.1 * g (z.1,z.2.1)) ∂intensity d α) =
      timeMass s c (n+1) q.1 * g q := by
  rw [link_mass h.meas h.harmonic h.mass,timeMass,pow_succ' (ENNReal.ofReal c)]

lemma two_terms (B : ℝ) (n : ℕ) (x : ℝ≥0∞) :
    4^n * ENNReal.ofReal (2*B) * x + 4^n * ENNReal.ofReal (2*B) * x =
      4^(n+1) * ENNReal.ofReal B * x := by
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,pow_succ]
  ring

theorem HeatData.discrepancy_bound (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    ‖discrepancy N P α w s g c H χ n q‖ₑ ≤
      4^n * ENNReal.ofReal B * (timeMass s c n q.1 * g q) := by
  induction n generalizing H B χ q with
  | zero => simp
  | succ n ih =>
    rw [(h.discrepancy_rec hN hH hb hχ n q hq).2,← h.link_timeMass,
      ← lintegral_const_mul' _ _ (four_pow_finite _ _)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono ?_)
    intro z
    dsimp only
    by_cases hz : s < z.1
    · rw [mul_left_comm,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      refine mul_le_mul' ENNReal.ofReal_toReal_le ((eNorm_add_le _ _).trans ?_)
      rw [← two_terms]
      exact add_le_add
        (ih (measurable_diff hH z) (diff_bound hb z) (hχ.after z) _ hz.le)
        (h.mixedTerm_bound hN (diff_bound hb z) hχ n _ hz.le)
    · simp [link,hz]

end NonlinearEW.Ordered
