import NonlinearEW.SobolevDyadic
import NonlinearEW.SobolevRepresent

/-!
# Summing the dyadic Sobolev bounds

The Fourier cutoff for the kth amplitude slice has squared frequency
2^(ke). Choosing q just above one gives geometric decay whenever
r > 2/e - 1. All estimates here use a normalized e-moment at most one.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

namespace Dyadic

variable {e r q : ℝ}

def exponent (e r q : ℝ) := e*(q-r) + 2*(1-e)

lemma split_power {B : ℝ} (hB : 1 ≤ B) (he : 0 < e) (hq : 1 < q) (r : ℝ) :
    (B^(-e))^(r-q) * (B^(1-e))^2 = B^(exponent e r q) ∧
    (B^(-e))^r * B^(2-e) ≤ B^(exponent e r q) := by
  have h₀ := zero_lt_one.trans_le hB
  rw [← Real.rpow_mul h₀.le,← Real.rpow_mul_natCast h₀.le,← Real.rpow_add h₀,
    ← Real.rpow_mul h₀.le,← Real.rpow_add h₀]
  unfold exponent
  constructor
  · congr 1; push_cast; ring
  · apply Real.rpow_le_rpow_of_exponent_le hB
    nlinarith

lemma split_exists (he : 1 < e) (hr : 2/e - 1 < r) :
    ∃ q : ℝ, 1 < q ∧ r ≤ q ∧ exponent e r q < 0 := by
  have h₀ := zero_lt_one.trans he
  have h' : 2/e < 2 := (div_lt_iff₀ h₀).mpr (by linarith)
  obtain ⟨q,hq,hq'⟩ := exists_between (show max 1 r < r + 2 - 2/e from
    max_lt (by linarith) (by linarith))
  refine ⟨q,(le_max_left _ _).trans_lt hq, (le_max_right _ _).trans hq.le,?_⟩
  have hd := (div_lt_iff₀ h₀).mp (show 2/e < r+2-q by linarith)
  unfold exponent
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {f : E → ℂ}

def weightMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (q : ℝ) :=
  ∫ z : E, (1+‖z‖^2)^(-q)

lemma weightMass_nn (q : ℝ) : 0 ≤ weightMass E q := integral_nonneg fun _ => by positivity

def regular (hr : 0 ≤ r) (hf : Integrable f) (h₂ : MemLp f 2 volume) : H^{-r}(E) :=
  represent hf (weighted_memLp hr hf h₂)

lemma regular_rep (hr : 0 ≤ r) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    Represents f (regular hr hf h₂) := represents_of_weighted _ _

lemma shell_sq_bound (he : 1 < e) (he₂ : e < 2) (hr : 0 ≤ r) (hq : 1 < q)
    (hrq : r ≤ q) (hd : (Module.finrank ℝ E : ℝ) < 2*q)
    (hf : Integrable f) (hi : Integrable (fun x => ‖f x‖^e)) (ha : mass e f ≤ 1) (k : ℕ) :
    ‖regular hr (shell_int hf k) (shell_L2 hf k)‖^2 ≤
      (weightMass E q + 2) * ((2:ℝ)^k)^(exponent e r q) := by
  let B := (2:ℝ)^k
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have h₀ := zero_lt_one.trans_le hB
  have hW := weightMass_nn (E:=E) q
  have h₁ : (∫ x, ‖shell f k x‖) ≤ B^(1-e) :=
    (shell_one he hi k).trans (mul_le_of_le_one_right (by positivity) ha)
  have h₂ : (∫ x, ‖shell f k x‖^2) ≤ 2 * B^(2-e) :=
    (shell_two he he₂ hi k).trans (mul_le_of_le_one_right (by positivity) ha)
  have hw : 0 < B^(-e) := by positivity
  apply (represent_split hr (shell_int hf k) (shell_L2 hf k) hrq hd hw).trans
  have hb := split_power hB (zero_lt_one.trans he) hq r
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ (B^(-e))^(r-q) * weightMass E q * (B^(1-e))^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) h₁ 2)
            (mul_nonneg (by positivity) hW)
      _ = _ := by rw [mul_comm _ (weightMass E q),mul_assoc,hb.1]
  · calc
      _ ≤ (B^(-e))^r * (2 * B^(2-e)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hb.2 (by norm_num)

lemma shell_bound (he : 1 < e) (he₂ : e < 2) (hr : 0 ≤ r) (hq : 1 < q)
    (hrq : r ≤ q) (hd : (Module.finrank ℝ E : ℝ) < 2*q)
    (hf : Integrable f) (hi : Integrable (fun x => ‖f x‖^e)) (ha : mass e f ≤ 1) (k : ℕ) :
    ‖regular hr (shell_int hf k) (shell_L2 hf k)‖ ≤
      Real.sqrt (weightMass E q + 2) * ((2:ℝ)^(exponent e r q / 2))^k := by
  have hW := weightMass_nn (E:=E) q
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    mul_comm (exponent e r q / 2),Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul_natCast (by positivity),
    show exponent e r q / 2 * (↑(2:ℕ):ℝ) = exponent e r q by push_cast; ring]
  exact shell_sq_bound he he₂ hr hq hrq hd hf hi ha k

lemma regular_step (hr : 0 ≤ r) (hf : Integrable f) (k : ℕ) :
    regular hr (trunc_int hf (k+1)) (trunc_L2 hf (k+1)) =
      regular hr (trunc_int hf k) (trunc_L2 hf k) +
        regular hr (shell_int hf k) (shell_L2 hf k) := by
  apply (regular_rep hr (trunc_int hf (k+1)) (trunc_L2 hf (k+1))).unique
  apply ((regular_rep hr (trunc_int hf k) (trunc_L2 hf k)).add
    (regular_rep hr (shell_int hf k) (shell_L2 hf k))).congr
  exact ae_of_all _ fun x => by simp [shell]
lemma uniform_bound (he : 1 < e) (he₂ : e < 2) (hr : 0 ≤ r) (hq : 1 < q)
    (hrq : r ≤ q) (hd : (Module.finrank ℝ E : ℝ) < 2*q) (hx : exponent e r q < 0)
    (hf : Integrable f) (hi : Integrable (fun x => ‖f x‖^e)) (ha : mass e f ≤ 1) (k : ℕ) :
    ‖regular hr (trunc_int hf k) (trunc_L2 hf k)‖ ≤
      1 + Real.sqrt (weightMass E q + 2) * (1 - (2:ℝ)^(exponent e r q / 2))⁻¹ := by
  let ρ := (2:ℝ)^(exponent e r q / 2)
  let C := Real.sqrt (weightMass E q + 2)
  have hρ₀ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum := hasSum_geometric_of_lt_one hρ₀ hρ₁
  have h (j : ℕ) : ‖regular hr (trunc_int hf j) (trunc_L2 hf j)‖ ≤
      1 + C * ∑ i ∈ Finset.range j, ρ^i := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
      apply le_of_sq_le_sq _ zero_le_one
      rw [one_pow]
      exact (represent_le_L2 hr (trunc_int hf 0) (trunc_L2 hf 0)).trans
        ((first_sq he₂ hi).trans ha)
    | succ j ih =>
      rw [regular_step hr hf,Finset.sum_range_succ,mul_add,← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add ih (shell_bound he he₂ hr hq hrq hd hf hi ha j))
  exact (h k).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left
      ((hsum.summable.sum_le_tsum (Finset.range k) (fun i _ => pow_nonneg hρ₀ _)).trans_eq
        hsum.tsum_eq) (Real.sqrt_nonneg _)) _)

end Dyadic
end NonlinearEW.Sobolev
