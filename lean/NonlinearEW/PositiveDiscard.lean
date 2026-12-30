import NonlinearEW.PositiveKeep
import NonlinearEW.PositiveFixedCap

/-!
# Total discarded energy, before inserting the endpoint

The retained and discarded masses are compared by a pointwise inequality
against the *first* power of the acceptance probability. This accounts
both for the omitted rows and for the change of the kernel on kept rows.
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

variable {m J : ℕ} {G ρ : ℝ}

def maskLoss (m : ℕ) (τ b : ℝ) := m * exp (-exp (b / (2*τ)))

theorem maskLoss_nn (m : ℕ) (τ b : ℝ) : 0 ≤ maskLoss m τ b := by
  unfold maskLoss
  positivity

def discard (n m J : ℕ) (τ M t b : ℝ) (u v : Row) :=
  ‖chi .free (n+1) τ M t u v - (keep n m J τ M t b u v).toReal‖ₑ ^ 2

@[fun_prop] theorem discard_meas {A : Type} [MeasurableSpace A] (n m J : ℕ) (τ M t b : ℝ)
    {u v : A → Row} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun q => discard n m J τ M t b (u q) (v q) := by
  unfold discard
  fun_prop

theorem discard_le (hτ : 0 < τ) (hb : 0 ≤ b) (he : maskLoss m τ b ≤ 1/2)
    (J n : ℕ) (M t : ℝ) (u v : Row) :
    discard n m J τ M t b u v + keep n m J τ M t b u v ≤
      ENNReal.ofReal (chi .free (n+1) τ M t u v) * ENNReal.ofReal (1+4*maskLoss m τ b) := by
  have hc := chi_nonneg .free (n+1) τ M t u v
  have hc' := chi_le_one .free (n+1) τ M t u v
  have he' := maskLoss_nn m τ b
  rw [discard,← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _),← ENNReal.ofReal_mul hc]
  by_cases hk : Kept n m J τ M t b u v
  · obtain ⟨j,hj⟩ := hk.2
    have ha := (strict_chi hj.2 hτ hb t).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.1.le) (exp_pos _).le)
    change 1 - _ ≤ maskLoss m τ b at ha
    rw [keep,indicator_of_mem hk,ENNReal.toReal_one,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith [mul_nonneg he' (show 0 ≤ chi .free (n+1) τ M t u v - 1/2 by linarith)])
  · rw [keep,indicator_of_notMem hk,ENNReal.toReal_zero,sub_zero,add_zero]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

def lostMass (n m J : ℕ) (α κ M t b : ℝ) :=
  dataMass n α κ M t (discard n m J (2-α) M t b)

theorem lostMass_le (ha : α < 2) (hb : 0 ≤ b) (he : maskLoss m (2-α) b ≤ 1/2)
    (J n : ℕ) (κ M t : ℝ) :
    lostMass n m J α κ M t b + dataMass n α κ M t (keep n m J (2-α) M t b) ≤
      energy .free (n+1) α κ M t * ENNReal.ofReal (1+4*maskLoss m (2-α) b) := by
  have h := dataMass_mono n α κ M t (discard_le (sub_pos.mpr ha) hb he J n M t)
  rw [dataMass_add n α κ M t (by unfold uncurry; fun_prop),
    dataMass_const n α κ M t (by unfold uncurry; fun_prop)] at h
  exact h

def unrestrictedCoeff (κ M τ t : ℝ) := 4*π / κ * enlargedC (zParam κ M τ) (t*τ)

def loss (m J : ℕ) (κ M τ t b : ℝ) :=
  t * unrestrictedCoeff κ M τ t * (1+4*maskLoss m τ b) -
    (t - strips m J τ b) * coefficient m κ M τ b

theorem Region.unrestricted_nn (w : Region κ M τ t G ρ) :
    0 ≤ unrestrictedCoeff κ M τ t :=
  mul_nonneg (div_nonneg (by positivity) w.lambda.le) (enlargedC_nonneg w.inside w.denominator)

theorem Setup.keep_sum_mass (h : Setup α β κ L b) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    ENNReal.ofReal (t - strips m J (2-α) b) * ENNReal.ofReal (totalMass m κ (β*L) (2-α) b) ≤
      ∑' n, dataMass n α κ (β*L) t (keep n m J (2-α) (β*L) t b) := by
  rw [totalMass,ENNReal.ofReal_sum_of_nonneg (fun i _ => h.mass_nn i),Finset.mul_sum]
  exact le_trans (sum_le_sum fun i hi => h.dataMass_keep ht (mem_range.mp hi) J)
    (sum_le_tsum ..)

theorem Setup.discarded_mass (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) t G ρ)
    (he : maskLoss m (2-α) b ≤ 1/2) (J : ℕ) [NeZero J] :
    (∑' n, lostMass n m J α κ (β*L) t b) +
        ENNReal.ofReal ((t - strips m J (2-α) b) * totalMass m κ (β*L) (2-α) b) ≤
      ENNReal.ofReal (t * (4*π*(2-α)) * enlargedC (zParam κ (β*L) (2-α)) (t*(2-α)) *
        (1+4*maskLoss m (2-α) b)) := by
  have ht := w.horizon
  have ha := h.tau
  have hc := enlargedC_nonneg w.inside w.denominator
  rw [ENNReal.ofReal_mul' (h.totalMass_nn _)]
  refine (add_le_add_right (h.keep_sum_mass ht.le m J) _).trans ?_
  rw [← tsum_add]
  refine (tsum_le_tsum (fun n => lostMass_le h.upper h.margin he J n κ (β*L) t)).trans ?_
  rw [ENNReal.tsum_mul_right,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (free_series_bound h.upper h.strength h.cap_pos le_rfl ht.le
    w.inside w.denominator) _

theorem Setup.loss_bound (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) t G ρ)
    (he : maskLoss m (2-α) b ≤ 1/2) (J : ℕ) [NeZero J] :
    0 ≤ loss m J κ (β*L) (2-α) t b ∧
      (∑' n, lostMass n m J α κ (β*L) t b) ≤
        ENNReal.ofReal (loss m J κ (β*L) (2-α) t b * (κ*(2-α))) := by
  have ht := w.horizon
  have ha := h.tau
  have hc := enlargedC_nonneg w.inside w.denominator
  have hk := w.lambda
  have he' := maskLoss_nn m (2-α) b
  have hs := h.discarded_mass w he J
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have hf' := (ENNReal.add_ne_top.mp hf).1
  have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_add hf' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal (by positivity)] at hv
  have hu : (∑' n, lostMass n m J α κ (β*L) t b).toReal ≤
      loss m J κ (β*L) (2-α) t b * (κ*(2-α)) := by
    rw [loss,sub_mul,coefficient,unrestrictedCoeff]
    have hl := (add_le_add_right (le_max_left
      ((t - strips m J (2-α) b) * totalMass m κ (β*L) (2-α) b) 0) _).trans hv
    refine (le_sub_iff_add_le.mpr hl).trans_eq ?_
    field_simp
  refine ⟨nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hu) (by positivity),?_⟩
  exact (ENNReal.ofReal_toReal hf').symm.le.trans (ENNReal.ofReal_le_ofReal hu)

end NonlinearEW.Positive
