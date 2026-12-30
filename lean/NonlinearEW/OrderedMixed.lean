import NonlinearEW.OrderedRaw

/-!
# Mixed and deterministic dual terms

For a measurable selection mask χ the two sides of the comparison
identity are series of these terms. The refined estimate retains the
entire Möbius coefficient inside the heat integral.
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

def mixedTerm (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) (H : Env (Fin d → ℝ) → ℝ) (χ : ℕ → Path (Fin d → ℝ) → ℝ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) :=
  ∫ p, mobius χ n p * response N P α w s g c H n q p ∂raw (intensity d α) n

def dualTerm (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (H : Env (Fin d → ℝ) → ℝ) (χ : ℕ → Path (Fin d → ℝ) → ℝ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) :=
  ∫ p, χ n p * heatKernel w s g n q p * expectedD N P H (range n) p ∂raw (intensity d α) n

lemma Mask.enorm {X : Type} [MeasurableSpace X] {ψ : ℕ → Path X → ℝ} (h : Mask ψ)
    (n : ℕ) (p : Path X) : ‖ψ n p‖ₑ ≤ 1 := by
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (h.bound _ _)).trans_eq ENNReal.ofReal_one

lemma Mask.enorm_mobius {X : Type} [MeasurableSpace X] [Zero X] {ψ : ℕ → Path X → ℝ}
    (h : Mask ψ) (n : ℕ) (p : Path X) : ‖mobius ψ n p‖ₑ ≤ 2^n := by
  rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal (h.mobius_bound _ _)).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

lemma heatKernel_le (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (p : Path (Fin d → ℝ)) :
    ‖heatKernel w s g n q p‖ₑ ≤ heatProduct w s g n q p := by
  rw [heatKernel,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

lemma two_pow_bound (n : ℕ) (B : ℝ) :
    ENNReal.ofReal (2^n * B) = 2^n * ENNReal.ofReal B := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

lemma four_pow_finite (n : ℕ) (B : ℝ) : (4:ℝ≥0∞)^n * ENNReal.ofReal B ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ENNReal.ofReal_ne_top

omit [IsSFiniteKernel N] in
lemma dual_bound (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (p : Path (Fin d → ℝ)) :
    ‖χ n p * heatKernel w s g n q p * expectedD N P H (range n) p‖ₑ ≤
      ENNReal.ofReal (2^n * B) * heatProduct w s g n q p := by
  have h := expectedD_bound (N:=N) (P:=P) hb (range n) p
  rw [card_range] at h
  rw [eNorm_mul,mul_comm,eNorm_mul,Real.eNorm_eq_ofReal_abs (expectedD _ _ _ _ _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h)
    ((mul_le_mul' (hχ.enorm n p) (heatKernel_le _ _ _ _ _ _)).trans_eq (one_mul _))

lemma HeatData.mixed_bound (h : HeatData α w s g c) (hN : SatisfiesMecke N P (intensity d α))
    (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (p : Path (Fin d → ℝ)) :
    ‖mobius χ n p * response N P α w s g c H n q p‖ₑ ≤
      4^n * ENNReal.ofReal B * heatProduct w s g n q p := by
  rw [eNorm_mul]
  refine (mul_le_mul' (hχ.enorm_mobius n p) (h.response_bound hN hb n q hq p)).trans_eq ?_
  rw [two_pow_bound,← mul_assoc,← mul_assoc,← mul_pow,show (2:ℝ≥0∞) * 2 = 4 by norm_num]

lemma HeatData.integrable_mixed (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (fun p => mobius χ n p * response N P α w s g c H n q p)
      (raw (intensity d α) n) := by
  refine h.integrable_raw n q hq ((hχ.measurable_mobius n).mul ?_) (four_pow_finite n B)
    (h.mixed_bound hN hb hχ n q hq)
  exact h.measurable_response (N:=N) (P:=P) (H:=fun _ => H) (q:=fun _ => q) n
    measurable_const measurable_id (hH.comp measurable_snd)

omit [IsSFiniteKernel N] in
lemma HeatData.integrable_dual (h : HeatData α w s g c)
    (hH : Measurable H) (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (fun p => χ n p * heatKernel w s g n q p *
      expectedD N P H (range n) p) (raw (intensity d α) n) :=
  h.integrable_raw n q hq (((hχ.meas n).mul
    (measurable_heatKernel_at h.meas h.harmonic.measurable s n q)).mul
      (measurable_expectedD hH _)) ENNReal.ofReal_ne_top (dual_bound hb hχ n q)

theorem HeatData.mixedTerm_bound (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hb : ∀ m, |H m| ≤ B) (hχ : Mask χ)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    ‖mixedTerm N P α w s g c H χ n q‖ₑ ≤
      4^n * ENNReal.ofReal B * (timeMass s c n q.1 * g q) := by
  rw [← h.raw_heat_mass,← lintegral_const_mul' _ _ (four_pow_finite n B)]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono (h.mixed_bound hN hb hχ n q hq))

theorem HeatData.mixedTerm_sharp (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hb : ∀ m, |H m| ≤ B)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    ‖mixedTerm N P α w s g c H χ n q‖ₑ ≤
      ENNReal.ofReal (2^n * B) * ∫⁻ p, heatProduct w s g n q p * ‖mobius χ n p‖ₑ
        ∂simplex (intensity d α) n q.1 := by
  have he (p) (hp : ¬ between s n q.1 p) : heatProduct w s g n q p * ‖mobius χ n p‖ₑ = 0 := by
    rw [heatProduct_off q hp,zero_mul]
  rw [← lintegral_raw_eq he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
  dsimp only
  rw [eNorm_mul,mul_comm,← mul_assoc]
  exact mul_le_mul' (h.response_bound hN hb n q hq p) le_rfl

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma dualTerm_simplex (n : ℕ) (q : ℝ × (Fin d → ℝ)) :
    dualTerm N P α w s g H χ n q =
      ∫ p, χ n p * heatKernel w s g n q p * expectedD N P H (range n) p
        ∂simplex (intensity d α) n q.1 := by
  apply integral_raw_eq (s:=s)
  intro p hp
  simp only [heatKernel,heatProduct_off q hp,ENNReal.toReal_zero,mul_zero,zero_mul]

end NonlinearEW.Ordered
