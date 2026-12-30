import NonlinearEW.PositiveFourthStep

/-!
# A fourth moment inequality for ordered compensated Poisson integrals

Iterating the two terms in the family inequality only costs a constant
per order. If the top coordinate is held fixed, the total mass of each
section is itself a nonempty marginal. Integrating its square thus
costs at most the product of the mass and the marginal bound.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Moment
open NonlinearEW.Ordered (Domain simplex I)
open NonlinearEW.Compensator
open StablePAM.SectionFour

variable {A : Type} [MeasurableSpace A] {ν : Measure A} [SigmaFinite ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {k : ℕ} {T : A → ℝ} {F : A → Ordered.Path (Fin d → ℝ) → ℝ}

def estimate (k : ℕ) (R v : ℝ≥0∞) := 240 ^ k * (v^2 + v * R)

omit [SigmaFinite ν] in
theorem estimate_step {Z : A → ℝ≥0∞} {R v : ℝ≥0∞} (k : ℕ) (hz : Measurable Z)
    (hR : ∀ z, Z z ≤ R) (hv : (∫⁻ z, Z z ∂ν) = v) :
    80 * (estimate k R v + ∫⁻ z, estimate k R (Z z) ∂ν) ≤ estimate (k+1) R v := by
  have h : (∫⁻ z, estimate k R (Z z) ∂ν) ≤ 2 * estimate k R v := by
    calc
      _ ≤ (∫⁻ z, 240 ^ k * (Z z * R + Z z * R) ∂ν) := by
        exact lintegral_mono fun z => mul_le_mul_right
          (add_le_add_left (show Z z ^ 2 ≤ Z z * R from by rw [sq]; gcongr; exact hR z) _) _
      _ = 240 ^ k * (v * R + v * R) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
          lintegral_add_left (hz.mul_const R), lintegral_mul_const _ hz, hv]
      _ ≤ 2 * estimate k R v := by
        rw [two_mul, estimate, mul_add _ (v*R)]
        gcongr <;> exact le_add_self
  refine (mul_le_mul_right (add_le_add_right h _) _).trans_eq ?_
  rw [estimate,estimate,pow_succ]
  ring

theorem family_fourth (hN : SatisfiesMecke N P (intensity d α)) (k : ℕ)
    (ht : Measurable T) (hf : Measurable (uncurry F))
    (hd : ∀ᵐ a ∂ν, Domain (simplex (intensity d α) k (T a)) (F a))
    {R : ℝ≥0∞} (hR : Marginals (intensity d α) k (density ν k T F) R) :
    fourthMoment N P α ν k T F ≤
      estimate k R (∫⁻ p, density ν k T F p ∂rowLaw (intensity d α) k) := by
  induction k generalizing A with
  | zero =>
    simp only [fourthMoment, Ordered.I_zero,lintegral_const,measure_univ,mul_one,
      rowLaw,lintegral_dirac,density,orderedSquare,Ordered.before,indicator,
      mem_ofPred_eq,↓reduceIte,estimate,pow_zero,one_mul]
    exact le_self_add
  | succ k ih =>
    have hm := density_meas ν (k+1) ht hf
    have hf₁ := ih measurable_snd.fst (cut_meas ht hf) (cut_domain ht hf hd)
    rw [density_free _ _ ht hf] at hf₁
    have hf₂ := hf₁ (hR.free hm)
    rw [← row_swap k hm] at hf₂
    let Z (z : Jump d) := ∫⁻ p, density ν (k+1) T F (push z p) ∂rowLaw (intensity d α) k
    have hz : Measurable Z := (hm.comp
      (measurable_row_push (A := Jump d × (ℕ → Jump d))
        measurable_fst measurable_snd)).lintegral_prod_right'
    refine (fourth_step hN ht hf hd).trans (le_trans ?_
      (estimate_step k hz (hR.total hm) (row_step k hm).symm))
    refine mul_le_mul_right (add_le_add hf₂ (lintegral_mono_ae ?_)) _
    filter_upwards [cut_domain_fixed ht hf hd] with z hz'
    have hg : Measurable (uncurry (fun a => cut T F (a,z))) :=
      (cut_meas ht hf).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hh := ih measurable_const hg hz'
    rw [density_fixed] at hh
    exact hh (hR.fixed hm z)

attribute [local irreducible] I

theorem ordered_fourth (hN : SatisfiesMecke N P (intensity d α))
    {t : ℝ} {f : Ordered.Path (Fin d → ℝ) → ℝ}
    (hd : Domain (simplex (intensity d α) k t) f)
    {R : ℝ≥0∞} (hR : Marginals (intensity d α) k (orderedSquare k t f) R) :
    (∫⁻ ω, ‖I (intensity d α) k t f (N ω)‖ₑ ^ 4 ∂P) ≤
      estimate k R (∫⁻ p, ‖f p‖ₑ ^ 2 ∂simplex (intensity d α) k t) := by
  have he := family_fourth hN k (ν := Measure.dirac ()) (T := fun _ => t) (F := fun _ => f)
    measurable_const (hd.meas.comp measurable_snd) (ae_of_all _ fun _ => hd) (R := R)
  have hi : density (Measure.dirac ()) k (fun _ => t) (fun _ => f) = orderedSquare k t f := by
    funext p
    simp only [density,lintegral_dirac]
  rw [hi] at he
  simp only [fourthMoment,lintegral_dirac,← pow_mul,show (2:ℕ)*2=4 by decide] at he
  rw [rowLaw_eq_raw] at he
  simpa only [orderedSquare,lintegral_indicator (Ordered.measurable_before _ _),simplex]
    using he hR

end Moment
end NonlinearEW.Positive
