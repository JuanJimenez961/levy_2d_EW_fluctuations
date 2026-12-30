import NonlinearEW.ExpansionSmooth

/-! Smooth real projections of the characteristic function. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


open Real

def wave (u θ x : ℝ) := cos (u*x-θ)
def first (u θ x : ℝ) := -u * sin (u*x-θ)
def curvature (u θ x : ℝ) := -(u^2) * cos (u*x-θ)
def third (u θ x : ℝ) := u^3 * sin (u*x-θ)
def freq (u : ℝ) := (1+|u|)^4

lemma freq_one (u : ℝ) : 1 ≤ freq u :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

lemma freq_pow (u : ℝ) (n : ℕ) (hn : n ≤ 4) : |u|^n ≤ freq u :=
  (pow_le_pow_left₀ (abs_nonneg u) (le_add_of_nonneg_left zero_le_one) n).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hn)

lemma wave_smooth (u θ : ℝ) :
    Smooth (wave u θ) (first u θ) (curvature u θ) (freq u) ∧
    Smooth (first u θ) (curvature u θ) (third u θ) (freq u) := by
  have hx (x : ℝ) : HasDerivAt (fun s => u*s-θ) u x := by
    simpa using ((hasDerivAt_id' x).const_mul u).sub_const θ
  have h₀ := zero_le_one.trans (freq_one u)
  have h₁ (x : ℝ) : HasDerivAt (wave u θ) (first u θ x) x := by
    unfold wave first
    convert (hx x).cos using 1
    ring
  have h₂ (x : ℝ) : HasDerivAt (first u θ) (curvature u θ x) x := by
    unfold first curvature
    convert (hx x).sin.const_mul (-u) using 1
    ring
  have h₃ (x : ℝ) : HasDerivAt (curvature u θ) (third u θ x) x := by
    unfold curvature third
    convert (hx x).cos.const_mul (-(u^2)) using 1
    ring
  have h₄ (x : ℝ) : HasDerivAt (third u θ) (u^4 * cos (u*x-θ)) x := by
    unfold third
    convert (hx x).sin.const_mul (u^3) using 1
    ring
  have b₁ (x : ℝ) : |first u θ x| ≤ freq u := by
    rw [first,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (by simpa only [pow_one] using freq_pow u 1 (by decide))
  have b₂ (x : ℝ) : |curvature u θ x| ≤ freq u := by
    rw [curvature,abs_mul,abs_neg,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (freq_pow u 2 (by decide))
  have b₃ (x : ℝ) : |third u θ x| ≤ freq u := by
    rw [third,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (freq_pow u 3 (by decide))
  have b₄ (x : ℝ) : |u^4 * cos (u*x-θ)| ≤ freq u := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (freq_pow u 4 (by decide))
  exact ⟨⟨h₀,h₁,h₂,b₁,b₂,fun x y => Bias.increment h₃ b₃ y x⟩,
    ⟨h₀,h₂,h₃,b₂,b₃,fun x y => Bias.increment h₄ b₄ y x⟩⟩

end NonlinearEW.Sharp.Expansion
