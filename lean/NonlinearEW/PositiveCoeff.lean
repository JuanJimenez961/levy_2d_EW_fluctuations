import NonlinearEW.PositiveFreeSeries
import NonlinearEW.PositiveTails

/-!
# The strict coefficient and its geometric tail

The normalized coefficient admits estimates uniform all the way down to
zero noise strength. Here the shifted series for the variance avoids
an apparent loss of one inverse power of the strength in the tail.
-/
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive
variable {κ M τ t G ρ b R z q K : ℝ} {m : ℕ}

def densityWeight (z : ℝ) (n : ℕ) := d (n+1) * z ^ n

theorem densityWeight_nn (hz : 0 ≤ z) (n : ℕ) : 0 ≤ densityWeight z n :=
  mul_nonneg (d_nonneg _) (pow_nonneg hz _)

/-- Simultaneous tail and moment bounds for the normalized coefficients. -/
structure Tail (R q K : ℝ) : Prop where
  rate : q ∈ Set.Ioo 0 1
  constant : 0 < K
  tail : ∀ z ∈ Set.Icc 0 R, ∀ m : ℕ,
    (∑' n : ℕ, densityWeight z (n+m)) ≤ K * q^m
  moment : ∀ z ∈ Set.Icc 0 R, ∀ m : ℕ,
    (∑ n ∈ range m, ((n:ℝ)+1) * densityWeight z n) ≤ K

theorem tail_exists (hR : R ∈ Ico 0 radius) : ∃ q K : ℝ, Tail R q K := by
  obtain ⟨w,hw,hw'⟩ := exists_between hR.2
  have h := geometric_of_series (a := fun n => d (n+1)) hR.1 hw (fun _ => d_nonneg _)
    (density_series (show w ∈ Ico 0 radius from ⟨hR.1.trans hw.le,hw'⟩)).summable
  obtain ⟨q,hq,K,hK,h⟩ := h 1
  simp only [pow_one] at h
  refine ⟨q,K,hq,hK,?_,?_⟩
  · intro z hz m
    refine le_trans ?_ ((h z hz).2 m)
    refine Summable.tsum_le_tsum ?_ ?_ ((summable_nat_add_iff m).mpr (h z hz).1)
    · intro i
      exact le_mul_of_one_le_left (densityWeight_nn hz.1 _)
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact (summable_nat_add_iff m).mpr
        (density_series ⟨hz.1,hz.2.trans_lt hR.2⟩).summable
  · intro z hz m
    have h₀ := (h z hz).2 0
    simp only [Nat.add_zero,pow_zero,mul_one] at h₀
    exact ((h z hz).1.sum_le_tsum _ (fun i _ =>
      mul_nonneg (by positivity) (densityWeight_nn hz.1 _))).trans h₀

theorem Tail.cost (s : Tail R q K) (hR : R < radius) (hz : z ∈ Set.Icc 0 R) (hb : 0 ≤ b) (m : ℕ) :
    density z - K * (q^m+2*b) ≤
      ∑ n ∈ range m, densityWeight z n * exp (-(2*b))^(n+1) := by
  have hw := density_series (show z ∈ Ico 0 radius from ⟨hz.1,hz.2.trans_lt hR⟩)
  have he : (∑ n ∈ range m, densityWeight z n) + (∑' n, densityWeight z (n+m)) =
      density z := (hw.summable.sum_add_tsum_nat_add _).trans hw.tsum_eq
  have hc (n : ℕ) : densityWeight z n - densityWeight z n * exp (-(2*b))^(n+1) ≤
      2*b * (((n:ℝ)+1) * densityWeight z n) := by
    have hh := Real.add_one_le_exp (((n:ℝ)+1)*(-(2*b)))
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul] at hh
    have hn := mul_le_mul_of_nonneg_left hh (densityWeight_nn hz.1 n)
    push_cast at hn
    linarith
  have ht := sum_le_sum (s := Finset.range m) fun i _ => hc i
  rw [sum_sub_distrib,← Finset.mul_sum] at ht
  linarith [s.tail z hz m,ht.trans (mul_le_mul_of_nonneg_left (s.moment z hz m)
    (show 0 ≤ 2*b by positivity))]

def ceilingCoeff (G ρ : ℝ) := 4*π*(2*baseConstant G ρ)

theorem ceilingCoeff_pos (G ρ : ℝ) : 0 < ceilingCoeff G ρ := by
  have := baseConstant_pos G ρ
  unfold ceilingCoeff
  positivity

namespace Region
variable (w : Region κ M τ t G ρ)
include w

theorem below_critical : κ ∈ Ico 0 critical := by
  refine ⟨w.lambda.le,?_⟩
  have he := (div_lt_iff₀ (by positivity : 0 < 4*π)).mp w.base_inside.2
  rwa [critical,mul_comm]

theorem total_nn (b : ℝ) (m : ℕ) : 0 ≤ coefficient m κ M τ b := by
  exact div_nonneg (sum_nonneg fun n _ => strictMass_nonneg _ w.lambda.le w.cap_pos w.pos.le _)
    (mul_nonneg w.lambda.le w.pos.le)

theorem coeff_upper (hb : 0 ≤ b) (m : ℕ) :
    coefficient m κ M τ b ≤ unrestrictedCoeff κ M τ t := by
  have hc := C_pos w.inside
  have hc' : C (zParam κ M τ) ≤ enlargedC (zParam κ M τ) (t*τ) := by
    rw [enlargedC,le_div_iff₀ (sub_pos.mpr w.denominator)]
    exact mul_le_of_le_one_right hc.le (sub_le_self _ (mul_nonneg
      (mul_nonneg w.horizon.le w.pos.le) hc.le))
  have hs := (hasSum_nat_add_iff' 1).mpr (free_series w.inside)
  simp only [sum_range_one,d_zero,zero_mul,sub_zero] at hs
  have hm := sum_le_hasSum (range m) (fun i _ =>
    mul_nonneg (d_nonneg _) (pow_nonneg w.zpos.le _)) hs
  have he : (∑ i ∈ range m, d (i+1) * zParam κ M τ ^ (i+1) * exp (-(2*b)) ^ (i+1)) ≤
      enlargedC (zParam κ M τ) (t*τ) :=
    le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right
      (mul_nonneg (d_nonneg _) (pow_nonneg w.zpos.le _))
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith)))) (hm.trans hc')
  have hκ := w.lambda
  have hτ := w.pos
  rw [coefficient,totalMass]
  unfold strictMass
  rw [← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4*π*τ by positivity)) (by positivity)).trans_eq ?_
  unfold unrestrictedCoeff
  field_simp

theorem coeff_lower (s : Tail (buffer G ρ) q K) (hb : 0 ≤ b) (m : ℕ) :
    variance κ - K * (q^m+2*b) ≤ coefficient m κ M τ b := by
  have hn : κ / (4*π) ∈ Set.Icc 0 (buffer G ρ) :=
    ⟨w.base_inside.1.le,w.base_le.trans w.below.le⟩
  rw [variance,coefficient,totalMass,Finset.sum_div]
  refine (s.cost w.inner.2 hn hb m).trans (sum_le_sum fun n _ => ?_)
  have hκ := w.lambda
  have hτ := w.pos
  calc
    _ = 4*π*τ * (d (n+1) * (κ / (4*π)) ^ (n+1) * exp (-(2*b)) ^ (n+1)) / (κ*τ) := by
          rw [pow_succ (κ / (4*π))]
          unfold densityWeight
          field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn.1 w.base_le _) (d_nonneg _)) (by positivity))
      (by positivity)) (by positivity)

theorem unrestricted_ceiling : unrestrictedCoeff κ M τ t ≤ ceilingCoeff G ρ := by
  have hk := w.lambda
  refine (mul_le_mul_of_nonneg_left w.enlargedC_linear
    (show 0 ≤ 4*π / κ by positivity)).trans_eq ?_
  unfold ceilingCoeff
  field_simp

theorem unrestricted_upper :
    unrestrictedCoeff κ M τ t ≤ variance κ + |4*π*freeCorrection G ρ t M| * τ := by
  have h := w.free_normalized
  rw [sigma_sq w.below_critical] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) w.pos.le) _)

end Region
end NonlinearEW.Positive
