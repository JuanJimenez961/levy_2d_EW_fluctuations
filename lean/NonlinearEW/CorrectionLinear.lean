import NonlinearEW.CorrectionLinearDerivative
import NonlinearEW.Flat
import NonlinearEW.GaussianLimit

/-!
# First-order correction for the normalized linear stochastic integral

The test can have either sign. Its variance may vanish. All statements
are independent of the coupling. The cutoff variable is the normalized
mark w, and the quadratic compensation defining the constant stops at 1.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open Linear

variable (D : Flat.Probe) {u : ℝ} {α : ℕ → ℝ}

/-- The constant C_B in the companion, with B = 1_{0<s<t} P_{t-s} h. -/
def constant : ℝ := ∫ q, ∫ w in Ioi (0:ℝ),
  (Real.cos (D.phi q*w) - 1 + if w ≤ 1 then (D.phi q*w)^2/2 else 0) / w^3

lemma constant_eq : constant D = coefficient D.data.o.asTest := by
  rw [constant,coefficient,D.kernel]

lemma Linear.bounded : ∀ q, |D.data.o.asTest.val q| ≤ D.data.o.C * (D.data.o.C * D.data.o.C) :=
  fun q => by simpa only [Observation.asTest,Real.norm_eq_abs] using D.data.o.kernel_bdd q

lemma shift_re (u : ℝ) :
    (shift D.data.o.asTest u).re = constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u := by
  rw [shift,Complex.add_re,integrated_re _ (bounded D),constant_eq,Complex.ofReal_re]

section Symbol
variable (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
include ha hb h

theorem linear_complex (hu : 0 < u) :
    Tendsto (fun n =>
      (signedCF D.data.o.asTest (α n) u -
        ↑(Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2))) / ↑(2-α n)) atTop
      (𝓝 ((↑(u^2*Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)):ℂ) *
        shift D.data.o.asTest u)) :=
  signedCF_first _ (bounded D) ha hb h hu

theorem linear_bigO (hu : 0 < u) :
    (fun n => signedCF D.data.o.asTest (α n) u -
      ↑(Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2))) =O[atTop] (fun n => 2-α n) :=
  signedCF_bigO _ (bounded D) ha hb h hu

theorem linear_real (hu : 0 < u) :
    Tendsto (fun n =>
      ((signedCF D.data.o.asTest (α n) u).re - Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)) /
        (u^2*Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)*(2-α n))) atTop
      (𝓝 (constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u)) := by
  rw [constant_eq]
  exact signedCF_real_first _ (bounded D) ha hb h hu

end Symbol

section Law
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) White.Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    {X : (n : ℕ) → Ω n → ℝ}
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
    (hX : ∀ n, IsIntegral D.data.o.asTest (α n) (N n) (P n) (X n))
include hN ha hb hX

lemma linear_char (n : ℕ) (u : ℝ) :
    charFun ((P n).map (X n)) u = signedCF D.data.o.asTest (α n) u := by
  obtain ⟨Y,hY,hl⟩ := exists_integral D.data.o.asTest (hN n) (ha n) (hb n)
  rw [Measure.map_congr ((hX n).ae_unique hY),hl]

include h

theorem linear_complex_law (hu : 0 < u) :
    Tendsto (fun n =>
      (charFun ((P n).map (X n)) u -
        ↑(Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2))) / ↑(2-α n)) atTop
      (𝓝 ((↑(u^2*Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)):ℂ) *
        shift D.data.o.asTest u)) := by
  simp_rw [linear_char D hN ha hb hX]
  exact linear_complex D ha hb h hu

theorem linear_bigO_law (hu : 0 < u) :
    (fun n => charFun ((P n).map (X n)) u -
      ↑(Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2))) =O[atTop] (fun n => 2-α n) := by
  simp_rw [linear_char D hN ha hb hX]
  exact linear_bigO D ha hb h hu

theorem linear_real_law (hu : 0 < u) :
    Tendsto (fun n =>
      ((charFun ((P n).map (X n)) u).re - Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)) /
        (u^2*Real.exp (-u^2*(D.data.o.asTest.variance:ℝ)/2)*(2-α n))) atTop
      (𝓝 (constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u)) := by
  simp_rw [linear_char D hN ha hb hX]
  exact linear_real D ha hb h hu

end Law
end NonlinearEW.Sharp.Correction
