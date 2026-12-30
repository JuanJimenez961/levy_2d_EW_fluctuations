import NonlinearEW.PositiveArea

/-!
# A single homogeneous chaos on a strict interval

The energy loses at most a strip at the left end of the time interval.
The fourth moment has a Gaussian pairing term and a term from the
nonempty marginals, exponentially small in the margin.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal


theorem Setup.energy (h : Setup α β κ L b) (g : Control T B H U) (a : Slab T l r)
    (ht : T ≤ t) (n : ℕ) :
    ENNReal.ofReal (area B (l+n*fromLog (2-α) 1 b) r) *
        ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) ≤
       (∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
         ∂Ordered.simplex (intensity 2 α) (n+1) t) ∧
    (∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
         ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
       ENNReal.ofReal (area B l r) * ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) := by
  rw [g.ofReal_area (add_nonneg a.left (h.gap_width n)) a.right,
    g.ofReal_area a.left a.right]
  exact strict_energy_bounds h.lower h.upper h.beta h.strength h.coupling
    h.cap_pos h.margin a.left (a.right.trans ht) g.meas n

theorem Setup.square (h : Setup α β κ L b) (g : Control T B H U) (a : Slab T l r)
    (ht : T ≤ t) (n : ℕ) :
    Ordered.Square (Ordered.simplex (intensity 2 α) (n+1) t)
      (strictKernel (2-α) β L b l r B n) :=
  Ordered.Square.of_finite (strictKernel_meas _ _ _ _ _ _ g.meas n)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (h.energy g a ht n).2)

def term (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) : Ω → ℝ :=
  (h.square g a ht n).variableL2 hN

theorem term_local (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) :
    Ordered.Determined N P (Prod.fst ⁻¹' Set.Ioo l r) (term hN h g a ht n) :=
  (h.square g a ht n).determined hN fun _ hp i hi => (strict_support hp).1 i hi

theorem term_v (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) :
    ENNReal.ofReal (Normal.v P (term hN h g a ht n)) =
       ∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
         ∂Ordered.simplex (intensity 2 α) (n+1) t := by
  have hs := h.square g a ht n
  rw [Normal.v,term,hs.variance hN,ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hs.meas.aestronglyMeasurable).mp hs.lp)
    (ae_of_all _ fun _ => by positivity)]
  exact lintegral_congr fun p => by rw [← eNorm_pow,Real.eNorm_eq_ofReal (by positivity)]

theorem term_v_bounds (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) :
    (area B l r - U * (n*fromLog (2-α) 1 b)) * strictMass n κ (β*L) (2-α) b ≤
      Normal.v P (term hN h g a ht n) ∧
    Normal.v P (term hN h g a ht n) ≤ area B l r * strictMass n κ (β*L) (2-α) b := by
  have he := h.energy g a ht n
  rw [← term_v hN h g a ht n,
    ← ENNReal.ofReal_mul (area_nn ..),← ENNReal.ofReal_mul (area_nn ..),
    ENNReal.ofReal_le_ofReal_iff (v_nn ..),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (area_nn ..) (h.mass_nn _))] at he
  exact ⟨(mul_le_mul_of_nonneg_right (g.area_loss a (h.gap_width n)) (h.mass_nn _)).trans he.1,he.2⟩

def fixedUpper (κ M τ b H : ℝ) (m : ℕ) :=
  H^2 * (M^2 * (1 + 8 * zParam κ M τ))^m * Real.exp (-(b/τ))

theorem Setup.fixedUpper_ofReal (h : Setup α β κ L b) (hH : 0 ≤ H) (n : ℕ) :
    ENNReal.ofReal (fixedUpper κ (β*L) (2-α) b H (n+1)) =
      fixedBound κ (β*L) (2-α) b (ENNReal.ofReal H) n := by
  have hz := h.z_nn
  have hm := h.cap_pos
  rw [fixedUpper,fixedBound,Chain.ee,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hH,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hm.le,ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 8 by norm_num)]
  norm_num
  ring

theorem Setup.fixedUpper_nn (h : Setup α β κ L b) (H : ℝ) (m : ℕ) :
    0 ≤ fixedUpper κ (β*L) (2-α) b H m := by
  have := h.z_nn
  unfold fixedUpper
  positivity

theorem Setup.fixedUpper_mono (h : Setup α β κ L b) (H : ℝ) :
    Monotone (fixedUpper κ (β*L) (2-α) b H) := by
  intro i j hij
  have hbase : 1 ≤ (β*L)^2 * (1 + 8 * zParam κ (β*L) (2-α)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.cap)
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h.z_nn))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase hij) (sq_nonneg _)) (Real.exp_pos _).le

theorem term_le_fourth (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) :
    (∫⁻ ω, ‖term hN h g a ht n ω‖ₑ ^ 4 ∂P) ≤
    ENNReal.ofReal (240^(n+1) * (Normal.v P (term hN h g a ht n) ^ 2 +
      Normal.v P (term hN h g a ht n) * fixedUpper κ (β*L) (2-α) b H (n+1))) := by
  have hv := v_nn P (term hN h g a ht n)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity)
    (mul_nonneg hv (h.fixedUpper_nn ..)),ENNReal.ofReal_mul hv,
    ENNReal.ofReal_pow hv,ENNReal.ofReal_pow (by positivity),h.fixedUpper_ofReal g.bound,
    term_v hN h g a ht n]
  norm_num only [ENNReal.ofReal_ofNat]
  exact strict_ordered_fourth hN h.lower h.upper h.beta h.strength h.coupling
    h.cap h.margin g.meas (g.point a) (h.square g a ht n).lp

theorem term_centered (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) :
    Centered P (term hN h g a ht n) :=
  Centered.from_lintegral (Lp.stronglyMeasurable _).measurable
    ((h.square g a ht n).mean hN)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (term_le_fourth hN h g a ht n))

theorem term_q (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (n : ℕ) :
    q P (term hN h g a ht n) ≤
    240^(n+1) * (Normal.v P (term hN h g a ht n) ^ 2 +
      Normal.v P (term hN h g a ht n) * fixedUpper κ (β*L) (2-α) b H (n+1)) := by
  have hv := v_nn P (term hN h g a ht n)
  have hf := h.fixedUpper_nn H (n+1)
  have hq := term_le_fourth hN h g a ht n
  rwa [← (term_centered hN h g a ht n).fourth_real,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hq

end NonlinearEW.Positive
