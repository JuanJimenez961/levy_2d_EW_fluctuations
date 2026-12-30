import NonlinearEW.HilbertParseval

/-!
# A dimension- and exponent-uniform Hilbert Poisson moment bound

Truncate according to the Hilbert norm and use the projected second
moment for the low part. The weighted tail argument gives the same
constant 4 as in the scalar case, for all 1 < p < 2.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert
open NonlinearEW.WeightedTail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} [IsFiniteMeasure P] {N : Kernel Ω (Atom A)} [IsSFiniteKernel N]
  {μ : Measure (Atom A)} [SigmaFinite μ]

namespace Jump

variable (G : Jump A H)

def low (t : ℝ) : Jump A H where
  val z m := if ‖G.val z m‖ ≤ t/2 then G.val z m else 0
  meas := Measurable.ite (measurableSet_le G.meas.norm measurable_const) G.meas measurable_const
  pred z y m h := by rw [G.pred z y m h]

def high (t : ℝ) : Jump A H where
  val z m := if ‖G.val z m‖ ≤ t/2 then 0 else G.val z m
  meas := Measurable.ite (measurableSet_le G.meas.norm measurable_const) measurable_const G.meas
  pred z y m h := by rw [G.pred z y m h]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
lemma low_le (t : ℝ) (z m) : ‖(G.low t).val z m‖ₑ ≤ ‖G.val z m‖ₑ := by
  simp only [low]
  split <;> simp

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
lemma high_le (t : ℝ) (z m) : ‖(G.high t).val z m‖ₑ ≤ ‖G.val z m‖ₑ := by
  simp only [high]
  split <;> simp

omit [CompleteSpace H] in
lemma split (t : ℝ) (hM : MeckeOn univ N P μ)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, G.compensated μ (N ω) =
      (G.low t).compensated μ (N ω) + (G.high t).compensated μ (N ω) := by
  have h₁ := (G.low t).ae_integrable hM (ne_top_of_le_ne_top hi
    (lintegral_mono fun ω => lintegral_mono fun z => G.low_le t z _))
  have h₂ := (G.high t).ae_integrable hM (ne_top_of_le_ne_top hi
    (lintegral_mono fun ω => lintegral_mono fun z => G.high_le t z _))
  filter_upwards [h₁,h₂] with ω hl hh
  have he (z m) : G.val z m = (G.low t).val z m + (G.high t).val z m := by
    simp only [low,high]
    split <;> simp
  unfold compensated centered
  simp_rw [he]
  rw [integral_add hl.1 hh.1,integral_add hl.2 hh.2]
  abel

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] in
lemma tail_add {t : ℝ} (ht : 0 < t) (x y : H) :
    tailFun t ‖x+y‖ ≤ loCost t * ‖x‖ₑ^(2:ℕ) + hiCost t * ‖y‖ₑ := by
  have h := quadratic_linear ht ‖x‖ (‖x+y‖-‖x‖)
  rw [add_sub_cancel,abs_of_nonneg (norm_nonneg _),eNorm_norm] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
  rw [Real.eNorm_eq_ofReal_abs,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x+y) x

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
lemma cost_eq {t : ℝ} (ht : 0 < t) (z m) :
    loCost t * ‖(G.low t).val z m‖ₑ^(2:ℕ) + hiCost t * (2 * ‖(G.high t).val z m‖ₑ) =
      4 * tailFun t ‖G.val z m‖ := by
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  simp only [low,high,tailFun,loCost,hiCost]
  split <;> simp only [eNorm_zero,mul_zero,add_zero,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0)] <;>
    simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)] <;>
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
  all_goals congr 1; ring
lemma tail_bound (hM : MeckeOn univ N P μ)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞) {t : ℝ} (ht : 0 < t) :
    (∫⁻ ω, tailFun t ‖G.compensated μ (N ω)‖ ∂P) ≤
      4 * ∫⁻ p, tailFun t ‖G.val p.2 (N p.1)‖ ∂(P.prod μ) := by
  let A := G.low t
  let B := G.high t
  have hb (z m) : ‖A.val z m‖ ≤ t/2 := by
    simp only [A,low]
    split
    · assumption
    · rw [norm_zero]; positivity
  have hA := A.second_moment hM (ne_top_of_le_ne_top hi
    (lintegral_mono fun ω => lintegral_mono fun z => G.low_le t z _)) hb (by positivity)
  have hB := B.first_moment hM
  have hA' := (A.sample_meas (N := N)).eNorm.pow_const (2:ℕ)
  have hB' := (B.sample_meas (N := N)).eNorm
  rw [← lintegral_prod _ hA'.aemeasurable] at hA
  rw [← lintegral_prod _ hB'.aemeasurable] at hB
  have hL : loCost t ≠ ∞ := ENNReal.ofReal_ne_top
  have hH : hiCost t ≠ ∞ := ENNReal.ofReal_ne_top
  have hm := ((A.measurable (N := N) (μ := μ)).eNorm.pow_const (2:ℕ)).const_mul (loCost t)
  calc
    _ ≤ ∫⁻ ω, loCost t * ‖A.compensated μ (N ω)‖ₑ^2 +
        hiCost t * ‖B.compensated μ (N ω)‖ₑ ∂P := by
      apply lintegral_mono_ae
      filter_upwards [G.split t hM hi] with ω hω
      rw [hω]
      exact tail_add ht _ _
    _ = loCost t * (∫⁻ ω, ‖A.compensated μ (N ω)‖ₑ^2 ∂P) +
        hiCost t * (∫⁻ ω, ‖B.compensated μ (N ω)‖ₑ ∂P) := by
      rw [lintegral_add_left hm,lintegral_const_mul' _ _ hL,lintegral_const_mul' _ _ hH]
    _ ≤ _ := by
      apply (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB)).trans_eq
      rw [← lintegral_const_mul' _ _ hL,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_const_mul' _ _ hH,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_add_left (hA'.const_mul (loCost t))]
      exact lintegral_congr fun a => G.cost_eq ht a.2 _

/-- The uniform 4 in the moment bound is independent of both p and H. -/
theorem moment (hM : MeckeOn univ N P μ)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) :
    (∫⁻ ω, ‖G.compensated μ (N ω)‖ₑ^p ∂P) ≤
      4 * ∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ^p ∂μ ∂P := by
  have hm := (G.sample_meas (N := N)).norm
  have h := WeightedTail.moment (P := P) (Q := P.prod μ) hp hp₂
    (G.measurable (N := N) (μ := μ)).norm.aemeasurable hm (fun t ht => by
      simpa only [abs_norm] using G.tail_bound hM hi ht)
  simp only [eNorm_norm] at h
  rw [← lintegral_prod _ ((G.sample_meas (N := N)).eNorm.pow_const p).aemeasurable]
  exact h

end Jump
end NonlinearEW.Hilbert
