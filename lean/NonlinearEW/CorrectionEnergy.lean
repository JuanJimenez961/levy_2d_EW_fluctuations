import NonlinearEW.CorrectionEnergyWeight

/-!
# Pair energies in the first-order characteristic-function expansion

* `keptMass_limit` gives the coefficient v₀/(2π) for the retained square.
* `weightedMass_bound` and `weightedMass_isBigO` estimate the error
  from the extra normalized marks at order (2−α)g.
* `weightedMass_limit` expresses the resulting negligibility on the
  scale 2−α+g.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter Asymptotics
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
open EnergyChange

variable (D : Flat.Probe) {M : ℝ}

def weightedConstant (M : ℝ) :=
  M^3 * (D.data.o.asTest.variance:ℝ) * (4 + 2*budget D) / (4*Real.pi)

lemma weightedConstant_nonneg (hM : 1 ≤ M) : 0 ≤ weightedConstant D M := by
  unfold weightedConstant
  positivity [zero_lt_one.trans_le hM, budget_nonneg D]

section
variable {α β : ℝ} (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)

include hα h₂ in
lemma weightedMass_nonneg (β : ℝ) : 0 ≤ weightedMass D α β M := by
  exact integral_nonneg fun z => integral_nonneg fun y =>
    mul_nonneg (add_nonneg (mark_nn hα h₂ le_rfl _ _) (mark_nn hα h₂ le_rfl _ _))
      (sq_nonneg _)

include hα h₂ hβ hM in
theorem weightedMass_bound (ha : fluctScale α β ≤ 1) :
    weightedMass D α β M ≤ weightedConstant D M * ((2-α) * g α (strength α β)) := by
  have he := formula D hα h₂ hβ hM true
  simp only [EnergyChange.amount,↓reduceIte] at he
  rw [he]
  have hk := g_pos h₂ (strength_pos hα hβ)
  have hm := zero_lt_one.trans_le hM
  have hj := budget_nonneg D
  have ht := sub_pos.mpr h₂
  refine (mul_le_mul_of_nonneg_left (weighted_row_integral D hα h₂ hβ hM ha)
    (by positivity)).trans ?_
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hm.le _) (small_ceiling hα hM) 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ g α (strength α β) / (4*Real.pi))) (by positivity)).trans_eq ?_
  unfold weightedConstant
  ring

end

variable {α β : ℕ → ℝ}
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include ha hb hβ h hg hM

theorem weightedMass_isBigO :
    (fun n => weightedMass D (α n) (β n) M) =O[atTop]
      (fun n => (2-α n) * g (α n) (strength (α n) (β n))) := by
  apply IsBigO.of_bound (weightedConstant D M)
  filter_upwards [(scale_limit hb h hg).eventually_le_const zero_lt_one] with n hn
  rw [Real.norm_of_nonneg (weightedMass_nonneg D (ha n) (hb n) _),
    Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr (hb n)).le
      (g_pos (hb n) (strength_pos (ha n) (hβ n))).le)]
  exact weightedMass_bound D (ha n) (hb n) (hβ n) hM hn

theorem weightedMass_limit :
    Tendsto (fun n => weightedMass D (α n) (β n) M /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have hv := (tau_limit h).const_mul (weightedConstant D M)
  rw [mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (weightedMass_nonneg D (ha n) (hb n) _)
      (add_pos (sub_pos.mpr (hb n)) (g_pos (hb n) (strength_pos (ha n) (hβ n)))).le) ?_ hv
  filter_upwards [(scale_limit hb h hg).eventually_le_const zero_lt_one] with n hn
  have ht := sub_pos.mpr (hb n)
  have hk := g_pos (hb n) (strength_pos (ha n) (hβ n))
  rw [div_le_iff₀ (add_pos ht hk),mul_assoc]
  exact (weightedMass_bound D (ha n) (hb n) (hβ n) hM hn).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left ht.le) ht.le) (weightedConstant_nonneg D hM))

end NonlinearEW.Sharp.Expansion
