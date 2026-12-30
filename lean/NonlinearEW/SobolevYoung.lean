import NonlinearEW.SobolevRepresent
import NonlinearEW.SobolevLocal

/-!
# A translated L¹–L² convolution bound for the multiplier proof
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

variable {k : E → ℝ}

lemma weighted_numeric {a b c : ℝ} (ha : 0 < a)
    (h : 0 ≤ a^2*c - (2*a*b)*b + b^2*a) : b^2 ≤ a*c := by
  apply le_of_mul_le_mul_left _ ha
  linarith

/-- Cauchy-Schwarz with nonnegative integrable weight. -/
lemma weighted_square {f : E → ℝ} (hk : Integrable k) (hp : ∀ y, 0 ≤ k y)
    (hf : Integrable (fun y => k y * f y))
    (hs : Integrable (fun y => k y * (f y)^2)) :
    (∫ y, k y * f y)^2 ≤ (∫ y, k y) * ∫ y, k y * (f y)^2 := by
  let a := ∫ y, k y
  let b := ∫ y, k y * f y
  have ha : 0 ≤ a := integral_nonneg hp
  rcases ha.eq_or_lt with ha₀|ha₀
  · have hk₀ := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp) hk).mp ha₀.symm
    have hb : (∫ y, k y * f y) = 0 := by
      rw [←integral_zero (μ:=volume) (α:=E) (G:=ℝ)]
      exact integral_congr_ae (hk₀.mono fun y hy => by simp [hy])
    rw [hb,zero_pow (by decide : (2:ℕ) ≠ 0),show (∫ y, k y) = 0 from ha₀.symm,zero_mul]
  have hpos : 0 ≤ ∫ y, a^2 * (k y * (f y)^2) - (2*a*b) * (k y * f y) + b^2 * k y := by
    apply integral_nonneg
    intro y
    convert mul_nonneg (hp y) (sq_nonneg (a * f y - b)) using 1
    ring
  rw [integral_add ((hs.const_mul (a^2)).sub' (hf.const_mul (2*a*b))) (hk.const_mul (b^2)),
    integral_sub (hs.const_mul (a^2)) (hf.const_mul (2*a*b)),integral_const_mul,integral_const_mul,
    integral_const_mul] at hpos
  exact weighted_numeric (a:=a) (b:=b) (c:=∫ y, k y * (f y)^2) ha₀ hpos

lemma translated_int {f : E → ℝ} (hk : Integrable k) (hf : Integrable f)
    (hmf : Measurable f) (hmk : Measurable k) :
    Integrable (uncurry (fun x y => k y * f (x+y))) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (uncurry (fun x y => k y * f (x+y)))
      (volume.prod volume) :=
    (hmk.comp measurable_snd).aestronglyMeasurable.mul
      (hmf.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  refine ⟨ae_of_all _ fun y => (hf.comp_add_right y).const_mul (k y),?_⟩
  simp only [uncurry_apply_pair,norm_mul,integral_const_mul,integral_add_right_eq_self (fun z => ‖f z‖)]
  exact hk.norm.mul_const (∫ x, ‖f x‖)


lemma young_square {f g : E → ℂ} {B : ℝ}
    (hk : Integrable k) (hm : Measurable k) (hp : ∀ y, 0 ≤ k y)
    (hf : MemLp f 2 volume) (hc : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B)
    (hg : ∀ x, ‖g x‖ ≤ ∫ y, k y * ‖f (x+y)‖) :
    (∫ x, ‖g x‖^2) ≤ (∫ y, k y)^2 * ∫ x, ‖f x‖^2 := by
  let F (x : E) := ‖f x‖^2
  let H (x y : E) := k y * F (x+y)
  have hF : Integrable F :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hH : Integrable (uncurry H) (volume.prod volume) :=
    translated_int hk hF (hc.norm.pow_const 2) hm
  have hi : Integrable (fun x => (∫ y, k y) * ∫ y, H x y) :=
    hH.integral_prod_left.const_mul (∫ y, k y)
  calc
    _ ≤ ∫ x, (∫ y, k y) * ∫ y, H x y := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
        (ae_of_all _ fun x => ?_)
      have hm' : Measurable (fun y => ‖f (x+y)‖) :=
        (hc.comp (measurable_const.add measurable_id)).norm
      have h₁ := hk.mul_bdd hm'.aestronglyMeasurable
        (ae_of_all _ fun y => (norm_norm _).le.trans (hb (x+y)))
      have h₂ := hk.mul_bdd (hm'.pow_const 2).aestronglyMeasurable (c:=B^2)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb (x+y)) 2)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hg x) 2).trans
        (weighted_square (f:=fun y => ‖f (x+y)‖) hk hp h₁ h₂)
    _ = _ := by
      rw [integral_const_mul,integral_integral_swap hH]
      simp only [H,integral_const_mul,integral_add_right_eq_self F,integral_mul_const]
      rw [sq (∫ y, k y),mul_assoc]

end Multiplier
end NonlinearEW.Sobolev
