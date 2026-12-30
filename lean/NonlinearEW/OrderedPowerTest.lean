import NonlinearEW.OrderedVisitBound

/-!
# A truncated fractional power as a test functional

Möbius inversion expands the solution after any prescribed insertions
into its nonnegative coefficients. Subadditivity controls the power by
a sum over the subrows.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}
open Finset
open NonlinearEW.Positive (delta delta_inversion)
variable {H : Env (Fin 2 → ℝ) → ℝ} {u : ℝ≥0∞}

def powerTest (u : ℝ≥0∞) (r R : ℝ) (H : Env (Fin 2 → ℝ) → ℝ)
    (m : Env (Fin 2 → ℝ)) : ℝ := min ((H m / u.toReal) ^ (r-1)) R

lemma powerTest_meas (hH : Measurable H) (u : ℝ≥0∞) (r R : ℝ) :
    Measurable (powerTest u r R H) :=
  ((hH.div_const _).pow_const _).min measurable_const

lemma powerTest_bound (hH : ∀ m, 0 ≤ H m) (u : ℝ≥0∞) (r : ℝ)
    (hR : 0 ≤ R) (m : Env (Fin 2 → ℝ)) :
    |powerTest u r R H m| ≤ R := by
  rw [powerTest,abs_of_nonneg
    (le_min (Real.rpow_nonneg (div_nonneg (hH _) ENNReal.toReal_nonneg) _) hR)]
  exact min_le_right _ _

lemma D_bound_on {m : Env (Fin 2 → ℝ)} {J : Finset ℕ} {A : ℝ}
    (hH : ∀ U ⊆ J, |H (m + additions p U)| ≤ A) :
    |D H J p m| ≤ 2^J.card * A := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _U ∈ J.powerset, A := by
      refine sum_le_sum fun U hU => ?_
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
        hH U (mem_powerset.mp hU)
    _ = _ := by simp

lemma powerTest_added {m : Env (Fin 2 → ℝ)} {U J : Finset ℕ} (hU : U ⊆ J)
    {f : Finset ℕ → ℝ≥0∞} (hD : ∀ V ⊆ J, D H V p m = (f V).toReal)
    (u : ℝ≥0∞) (hr : 1 < r) (hr' : r ≤ 2) (hR : 0 ≤ R) :
    |powerTest u r R H (m + additions p U)| ≤
      ∑ V ∈ J.powerset, ((f V).toReal / u.toReal) ^ (r-1) := by
  have he : H (m + additions p U) = ∑ V ∈ U.powerset, (f V).toReal := by
    refine (delta_inversion (fun K => H (m + additions p K)) U).symm.trans ?_
    exact sum_congr rfl fun V hv => hD V ((mem_powerset.mp hv).trans hU)
  have h₀ (V : Finset ℕ) : 0 ≤ (f V).toReal / u.toReal :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [powerTest,he,sum_div,abs_of_nonneg (le_min
    (Real.rpow_nonneg (sum_nonneg fun V _ => h₀ V) _) hR)]
  exact (min_le_left _ _).trans
    ((sum_rpow_subadditive _ h₀ (sub_pos.mpr hr) (by linarith) U.powerset).trans
      (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hU)
        fun V _ _ => Real.rpow_nonneg (h₀ V) _))

theorem D_powerTest {m : Env (Fin 2 → ℝ)} {J : Finset ℕ}
    {f : Finset ℕ → ℝ≥0∞} (hD : ∀ V ⊆ J, D H V p m = (f V).toReal)
    (hu : u ≠ 0) (hu' : u ≠ ∞) (hr : 1 < r) (hr' : r ≤ 2) (hR : 0 ≤ R) :
    ‖D (powerTest u r R H) J p m‖ₑ ≤ 2^J.card *
      ∑ V ∈ J.powerset, (f V / u) ^ (r-1) := by
  rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal
    (D_bound_on (fun _ hU => powerTest_added hU hD u hr hr' hR))).trans ?_
  have h₀ (V : Finset ℕ) : 0 ≤ (f V).toReal / u.toReal :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_sum_of_nonneg (fun V _ => Real.rpow_nonneg (h₀ V) _)]
  refine mul_le_mul' le_rfl (sum_le_sum fun V _ => ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg (h₀ V) (sub_nonneg.mpr hr.le),
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hu hu'), ENNReal.ofReal_toReal hu']
  exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _)
    (sub_nonneg.mpr hr.le)

end NonlinearEW.Ordered
