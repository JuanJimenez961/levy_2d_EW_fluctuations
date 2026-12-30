import NonlinearEW.PositiveDiscard
import NonlinearEW.OrderedSecond

/-!
# A common latest-vertex coordinate for the full and restricted kernels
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

variable {m J : ℕ} {F G : Row → Row → ℝ} {R : Row → Row → ℝ≥0∞}

def weighted (n : ℕ) (β L t : ℝ) (B : ℝ × Plane → ℝ)
    (F : Row → Row → ℝ) (p : Ordered.Path Plane) : ℝ :=
  {p | descending (n+1) t (clockRow p)}.indicator
    (fun q => F (clockRow q) (sizeRow β q) *
      (B ((q 0).1,(q 0).2.1) * (innerProduct β L n q).toReal)) p

theorem weighted_meas (n : ℕ) (β L t : ℝ) (hB : Measurable B)
    (hF : Measurable (uncurry F)) : Measurable (weighted n β L t B F) :=
  ((hF.comp (measurable_clockRow.prodMk (by fun_prop))).mul
    (Measurable.mul (by fun_prop) (innerProduct_meas _ _ _).ennreal_toReal)).indicator
      (measurable_descending _ measurable_const measurable_clockRow)

theorem weighted_sub (n : ℕ) (β L t : ℝ) (B : ℝ × Plane → ℝ) (p : Ordered.Path Plane)
    (F G : Row → Row → ℝ) :
    weighted n β L t B F p - weighted n β L t B G p =
      weighted n β L t B (fun u v => F u v - G u v) p := by
  by_cases hd : descending (n+1) t (clockRow p) <;> simp [weighted,hd,sub_mul]

theorem weighted_square (n : ℕ) (β L t : ℝ) (B : ℝ × Plane → ℝ) (F : Row → Row → ℝ)
    (p : Ordered.Path Plane) :
    ‖weighted n β L t B F p‖ₑ ^ 2 =
      freeSquare n β L t B (fun u v => ‖F u v‖ₑ ^ 2) p := by
  by_cases hd : descending (n+1) t (clockRow p)
  · rw [weighted,freeSquare,indicator_of_mem hd,indicator_of_mem hd,eNorm_mul,eNorm_mul,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (innerProduct_finite _ _ _ _),
      mul_pow,mul_pow,mul_assoc]
  · simp [weighted,freeSquare,hd]

theorem Setup.weighted_bound (h : Setup α β κ L b) (g : Control t B H U) (n : ℕ)
    (hF : Measurable (uncurry F)) (hR : Measurable (uncurry R))
    (he : ∀ u v, ‖F u v‖ₑ ^ 2 ≤ R u v) :
    (∫⁻ p, ‖weighted n β L t B F p‖ₑ ^ 2 ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      dataMass n α κ (β*L) t R * ENNReal.ofReal U := by
  simp_rw [weighted_square]
  rw [freeSquare_mass h.lower h.beta h.coupling L t g.meas n (hF.eNorm.pow_const _),
    ← dataMass_const n α κ (β*L) t hR]
  apply lintegral_mono_ae
  filter_upwards [times_ae (n+1) t] with u hu
  exact lintegral_mono fun v => mul_le_mul_right (mul_le_mul' (he u v) (g.slice _ hu.1)) _

def freeKernel (τ β L t : ℝ) (B : ℝ × Plane → ℝ) (n : ℕ) :=
  weighted n β L t B (chi .free (n+1) τ (β*L) t)

theorem freeKernel_meas (τ β L t : ℝ) (hB : Measurable B) (n : ℕ) :
    Measurable (freeKernel τ β L t B n) :=
  weighted_meas _ _ _ _ hB (by unfold uncurry; fun_prop)

theorem Setup.freeKernel_bound (h : Setup α β κ L b) (g : Control t B H U) (n : ℕ) :
    (∫⁻ p, ‖freeKernel (2-α) β L t B n p‖ₑ ^ 2 ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      Positive.energy .free (n+1) α κ (β*L) t * ENNReal.ofReal U := by
  refine h.weighted_bound g n (by unfold uncurry; fun_prop) (R := fun u v =>
    ENNReal.ofReal (chi .free (n+1) (2-α) (β*L) t u v)) (by unfold uncurry; fun_prop) ?_
  intro u v
  rw [Real.eNorm_eq_ofReal (chi_nonneg ..),sq]
  exact mul_le_of_le_one_right bot_le (ENNReal.ofReal_le_one.mpr (chi_le_one ..))

def gridKernel (m J : ℕ) (τ β L t b : ℝ) (B : ℝ × Plane → ℝ) (n : ℕ) :=
  weighted n β L t B (fun u v => (keep n m J τ (β*L) t b u v).toReal)

theorem gridKernel_meas (m J : ℕ) (τ β L t b : ℝ) (hB : Measurable B) (n : ℕ) :
    Measurable (gridKernel m J τ β L t b B n) :=
  weighted_meas _ _ _ _ hB (by unfold uncurry; fun_prop)

theorem gridKernel_zero (hm : m ≤ n) (J : ℕ) (τ β L t b : ℝ) (B : ℝ × Plane → ℝ) :
    gridKernel m J τ β L t b B n = 0 := by
  funext p
  simp [gridKernel,weighted,indicator,keep,Kept,not_lt.mpr hm]

theorem gridKernel_sum (ht : 0 ≤ t) (hn : n < m) (J : ℕ) [NeZero J] (τ β L b : ℝ)
    (B : ℝ × Plane → ℝ) (p : Ordered.Path Plane) :
    gridKernel m J τ β L t b B n p =
      ∑ j : Fin J, strictKernel τ β L b (leftTime t j) (rightTime t j) B n p := by
  have he (j : Fin J) :
      strictKernel τ β L b (leftTime t j) (rightTime t j) B n p =
      weighted n β L t B (fun u v => (retention n τ (β*L) b (leftTime t j) (rightTime t j)
        u v).toReal) p := by
    by_cases h : retained n τ (β*L) b (leftTime t j) (rightTime t j)
        (clockRow p) (sizeRow β p)
    · have a := segment ht j
      rw [strictKernel_eq h,weighted,indicator_of_mem (h.descending a.left a.right),retention,
        indicator_of_mem h,ENNReal.toReal_one,one_mul]
    · simp [strictKernel_zero h,weighted,retention,h,indicator]
  simp_rw [he]
  by_cases hd : descending (n+1) t (clockRow p)
  · simp only [gridKernel,weighted,indicator,Set.mem_ofPred_eq,hd,ite_true,keep_sum ht hn]
    rw [ENNReal.toReal_sum,Finset.sum_mul]
    intro j _
    unfold retention
    by_cases hr : retained n τ (β*L) b (leftTime t j) (rightTime t j)
        (clockRow p) (sizeRow β p) <;> simp [hr]
  · simp [gridKernel,weighted,hd]

theorem Setup.discarded_kernel (h : Setup α β κ L b) (g : Control t B H U) (m J n : ℕ) :
    (∫⁻ p, ‖freeKernel (2-α) β L t B n p - gridKernel m J (2-α) β L t b B n p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
        lostMass n m J α κ (β*L) t b * ENNReal.ofReal U := by
  simp_rw [freeKernel,gridKernel,weighted_sub]
  exact h.weighted_bound g n (by unfold uncurry; fun_prop)
    (R := discard n m J (2-α) (β*L) t b) (by unfold uncurry; fun_prop)
    (fun _ _ => le_rfl)

theorem Setup.discarded_sum (h : Setup α β κ L b) (g : Control t B H U)
    {G ρ : ℝ} (w : Region κ (β*L) (2-α) t G ρ)
    (he : maskLoss m (2-α) b ≤ 1/2) (J : ℕ) [NeZero J] :
    (∑' n, ∫⁻ p, ‖freeKernel (2-α) β L t B n p - gridKernel m J (2-α) β L t b B n p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
        ENNReal.ofReal (loss m J κ (β*L) (2-α) t b * (κ*(2-α)) * U) := by
  refine (tsum_le_tsum (fun n => h.discarded_kernel g m J n)).trans ?_
  rw [ENNReal.tsum_mul_right,ENNReal.ofReal_mul' g.energy]
  exact mul_le_mul_left (h.loss_bound w he J).2 _

end NonlinearEW.Positive
