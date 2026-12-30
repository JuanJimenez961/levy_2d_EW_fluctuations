import NonlinearEW.JointLaw
import NonlinearEW.LinearPAM

/-!
# Flat initial condition in dimension two

The field is the measurable limit of compensated lower-cutoff solutions.
All coordinates in a row use the same noise. The tests may have either sign.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

structure Probe where
  t : ℝ
  ht : 0 < t
  h : Space 2 → ℝ
  measurable : Measurable h
  integrable : Integrable h
  bound : ℝ
  bounded : ∀ x, ‖h x‖ ≤ bound

def Probe.data (D : Probe) : Data where
  o := {
    time := D.t, pos := D.ht, initial := fun _ => 1, test := D.h, response := fun _ => 1
    C := max 1 D.bound, nn := zero_le_one.trans (le_max_left _ _)
    initMeas := measurable_const, testMeas := D.measurable, testInt := D.integrable
    respMeas := measurable_const
    initBdd := fun _ => by rw [norm_one]; exact le_max_left _ _
    testBdd := fun x => (D.bounded x).trans (le_max_right _ _)
    respBdd := fun _ => by rw [norm_one]; exact le_max_left _ _ }
  f := {
    f := id, df := fun _ => 1, C := 1, nn := zero_le_one
    lip := by simp, bdd := by simp, meas := measurable_const
    taylor := by intro x y; simp [sq_nonneg] }
  df := rfl

theorem Probe.affine (D : Probe) : D.data.Affine := fun x y => (one_mul (x-y)).symm

def Probe.phi (D : Probe) (q : SpaceTime 2) : ℝ :=
  if q.1 ∈ Ioo 0 D.t then evolve D.h (D.t-q.1) q.2 else 0

lemma heat_one {s : ℝ} (hs : 0 < s) (x : Space 2) :
    evolve (fun _ => 1) s x = 1 := by
  simp only [evolve, mul_one, integral_density hs]

theorem Probe.kernel (D : Probe) : D.data.o.asTest.val = D.phi := by
  have hh : D.data.o.terminal = D.h := funext fun x => mul_one (D.h x)
  funext q
  change D.data.o.kernel q = _
  rw [Observation.kernel, hh]
  change (if q.1 ∈ Ioo 0 D.t then
    evolve (fun _ => 1) q.1 q.2 * evolve D.h (D.t-q.1) q.2 else 0) = _
  unfold phi
  split_ifs with hs
  · rw [heat_one hs.1, one_mul]
  · rfl

private lemma chains (m : Profile) (c : ℝ≥0∞)
    (hm : ∀ r, 0 < r.1 → m.val r = c) (w : ℝ → ℝ≥0∞)
    (n : Measure Profile.Z) (k : ℕ) (q : SpaceTime 2) (hq : 0 < q.1) :
    chain heat w 0 m.val n k q = c * chain heat w 0 Profile.flat.val n k q := by
  induction k generalizing q with
  | zero => simp only [chain, hm q hq, Profile.flat, mul_one]
  | succ k ih =>
    simp only [chain]
    have hc : c ≠ ∞ := (hm (1,0) zero_lt_one) ▸ m.finite (1,0) zero_le_one
    rw [← lintegral_const_mul' _ _ hc]
    refine lintegral_congr (fun z => ?_)
    by_cases hz : 0 < z.1
    · rw [ih (z.1,z.2.1) hz, mul_left_comm]
    · simp [link,hz]

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma steps (m : Profile) (c : ℝ≥0∞)
    (hm : ∀ r, 0 < r.1 → m.val r = c) (N : Kernel Ω Profile.Z) (α β : ℝ)
    (q : SpaceTime 2) (hq : 0 < q.1) (k : ℕ) (ω : Ω) :
    m.step N α β q k ω = c.toReal * Profile.flat.step N α β q k ω := by
  unfold Profile.step Profile.top sol
  simp_rw [fun j => chains m c hm (weightTop β (invLevel k)) (N ω) j q hq]
  rw [ENNReal.tsum_mul_left, mul_left_comm, ENNReal.toReal_mul]

theorem Probe.positive_profile (D : Probe) (r : SpaceTime 2) (hr : 0 < r.1) : D.data.m.val r = 1 := by
  have hp : D.data.plus = fun _ => 1 := funext fun x => max_eq_left zero_le_one
  have he : D.data.m.real r = 1 := by
    unfold Data.m
    rw [Profile.fromInitial_real D.data.plus _ _ _ (fun x => le_max_right _ _) _ hr, hp, heat_one hr]
  rw [← ENNReal.ofReal_toReal (D.data.m.finite r hr.le)]
  change ENNReal.ofReal (D.data.m.real r) = _
  rw [he, ENNReal.ofReal_one]

theorem Probe.negative_profile (D : Probe) (r : SpaceTime 2) (hr : 0 < r.1) : D.data.n.val r = 0 := by
  have hp : D.data.minus = fun _ => 0 := funext fun x => max_eq_right (neg_nonpos.mpr zero_le_one)
  have he : D.data.n.real r = 0 := by
    unfold Data.n
    rw [Profile.fromInitial_real D.data.minus _ _ _ (fun x => le_max_right _ _) _ hr, hp]
    simp [evolve]
  rw [← ENNReal.ofReal_toReal (D.data.n.finite r hr.le)]
  change ENNReal.ofReal (D.data.n.real r) = _
  rw [he, ENNReal.ofReal_zero]

theorem Probe.cut_field (D : Probe) (N : Kernel Ω Profile.Z) (α β : ℝ) (k : ℕ)
    (q : SpaceTime 2) (hq : 0 < q.1) (ω : Ω) :
    D.data.uCut N α β k q ω = Profile.flat.step N α β q k ω := by
  unfold Data.uCut
  rw [steps D.data.m 1 D.positive_profile N α β q hq,
    steps D.data.n 0 D.negative_profile N α β q hq,
    ENNReal.toReal_zero, ENNReal.toReal_one, zero_mul, one_mul, sub_zero]

/-- The two profiles in the signed decomposition reduce to one and zero.
This equality holds for the measurable representatives before spatial testing. -/
theorem Probe.field (D : Probe) (N : Kernel Ω Profile.Z) (α β : ℝ)
    (q : SpaceTime 2) (hq : 0 < q.1) (ω : Ω) :
    D.data.u N α β q ω = Profile.flat.full N α β q ω := by
  unfold Data.u Profile.full
  simp only [steps D.data.m 1 D.positive_profile N α β q hq, steps D.data.n 0 D.negative_profile N α β q hq,
    ENNReal.toReal_zero, ENNReal.toReal_one, zero_mul, one_mul, liminf_const, sub_zero]

def Probe.fluctuation (D : Probe) (N : Kernel Ω Profile.Z) (α β : ℝ) (ω : Ω) :=
  (∫ x, D.h x * (Profile.flat.full N α β (D.t,x) ω - 1)) /
    ((α * β ^ α / (2 - α)) ^ α⁻¹)

theorem Probe.normalization (D : Probe) (N : Kernel Ω Profile.Z) (α β : ℝ) :
    D.data.normalized N α β = D.fluctuation N α β := by
  funext ω
  unfold Data.normalized Data.observation fluctuation
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change D.h x * (D.data.u N α β (D.t,x) ω - evolve (fun _ => 1) D.t x) = _
  rw [D.field N α β (D.t,x) D.ht, heat_one D.ht]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

/-- Equivalence of the two weak-coupling conditions in Theorem 1.1. -/
theorem weak_iff (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 0) ↔
    Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0) := by
  have he (a b : ℝ) (ha : 1 < a) (hb : a < 2) (hp : 0 < b) :
      a * b ^ a / (2 - a)^2 = a * ((b / (2 - a)) * correction a) ^ a := by
    have ht := sub_pos.mpr hb
    have h0 := zero_lt_one.trans ha
    unfold correction
    rw [Real.mul_rpow (div_pos hp ht).le (Real.rpow_pos_of_pos ht _).le,
        Real.div_rpow hp.le ht.le, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ h0.ne',
        show -(2-a) = a-2 by ring, Real.rpow_sub ht, Real.rpow_two]
    have hu := Real.rpow_pos_of_pos ht a
    field_simp
  have hc := correction_limit hb h
  constructor
  · intro hg
    have hl := ((hg.div h (by norm_num)).rpow (h.inv₀ (by norm_num))
      (Or.inr (by norm_num))).div hc one_ne_zero
    rw [zero_div, Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0), zero_div] at hl
    refine hl.congr fun n => ?_
    have ht := sub_pos.mpr (hb n)
    have h0 := zero_lt_one.trans (ha n)
    have hp : 0 < correction (α n) := Real.rpow_pos_of_pos ht _
    simp only [Pi.div_apply]
    rw [he _ _ (ha n) (hb n) (hβ n), mul_div_cancel_left₀ _ h0.ne',
      Real.rpow_rpow_inv (mul_pos (div_pos (hβ n) ht) hp).le h0.ne',
      mul_div_cancel_right₀ _ hp.ne']
  · intro hr
    have hl := h.mul ((hr.mul hc).rpow h (Or.inr (by norm_num)))
    rw [zero_mul, Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0), mul_zero] at hl
    exact hl.congr fun n => (he _ _ (ha n) (hb n) (hβ n)).symm

/-- Theorem 1.1. Joint convergence to the heat convolution of one white noise. -/
theorem joint_limit (D : ι → Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n => Joint.vector fun i => (D i).fluctuation (N n) (α n) (β n))
      atTop id P (multivariateGaussian 0
        (Matrix.of fun i j => ∫ q, (D i).phi q * (D j).phi q)) := by
  choose X hX using fun i n =>
    exists_integral (D i).data.o.asTest (hN n) (ha n) (hb n)
  have H := Joint.joint_of_comparison (fun i => (D i).data.o.asTest) hN ha hb h
    (X := X) (Y := fun i n => (D i).data.normalized (N n) (α n) (β n))
    (fun i n => (hX i n).1) (fun i n => (D i).data.normalized_meas)
    (fun i n => (D i).data.normalized_int (hN n) (ha n) (hb n) (hβ n).le)
    (fun i => (D i).data.affine_comparison (D i).affine hN ha hb hβ h hg
      (fun n => (hX i n).1))
  simpa only [Probe.normalization, Joint.gram, Probe.kernel] using H
end NonlinearEW.Flat
