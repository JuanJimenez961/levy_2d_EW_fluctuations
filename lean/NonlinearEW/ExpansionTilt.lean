import NonlinearEW.ExpansionDual

/-! Three applications of the Mecke identity give a quadratic estimate for the tilted remainder. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {F d e : ℝ → ℝ} {B : ℝ}

lemma Smooth.triple (h : Smooth F d e C) (u v x z : ℝ) :
    |delta F u v (x+z)-delta F u v x| ≤ C * |u| * |v| * |z| := by
  have hd (s : ℝ) : HasDerivAt (delta F u v) (delta d u v s) s := by
    have he (t : ℝ) : HasDerivAt (fun t => F (t+u)-F t) (d (t+u)-d t) t :=
      (HasDerivAt.comp_add_const t u (h.first (t+u))).sub (h.first t)
    exact (HasDerivAt.comp_add_const s v (he (s+v))).sub (he s)
  simpa only [add_sub_cancel_left] using Bias.increment hd (h.mixed u v) x (x+z)

lemma delta_meas (hm : Measurable F) (u v : ℝ) : Measurable (delta F u v) :=
  ((hm.comp ((measurable_id.add_const v).add_const u)).sub
    (hm.comp (measurable_id.add_const v))).sub
      ((hm.comp (measurable_id.add_const u)).sub hm)

lemma delta_four (hB : ∀ x, |F x| ≤ B) (u v x : ℝ) :
    |delta F u v x| ≤ (B+B)+(B+B) :=
  (abs_sub _ _).trans (add_le_add (delta_bound hB u (x+v)) (delta_bound hB u x))

lemma kernel_zero (z y : Z) (hy : ¬ y.1 ≤ D.t) : K D α β a b z y = 0 := by
  by_cases hz : y.1 < z.1
  · have hx : ¬ z.1 < D.t := not_lt.mpr ((le_of_not_ge hy).trans hz.le)
    simp [K,q,Stein.product,Flat.Probe.phi,hx]
  simp [K,link,hz]

def tripleCost (M : ℝ) := cap D M * tangentCost D M

include hN hα h₂ hβ ha hb hM hlim in
theorem tilted (h : Smooth F d e C) (hf : ∀ x, |F x| ≤ B) :
    |∫ ω,(Y D N α β a b ω-J D α a b (N ω)-R D α β a b (N ω)) *
      F (J D α a b (N ω)) ∂P| ≤ C*tripleCost D M*fluctScale α β^2 := by
  have hm := (continuous_iff_continuousAt.mpr (fun x => (h.first x).continuousAt)).measurable
  rw [cubic_identity D hN hα h₂ hβ ha hb hm hf]
  let V := fun z y : Z =>
    if y.1 ≤ D.t then ∫ ω, (pre α β a b (y.1,y.2.1) (N ω)-1) *
        delta F (q D α a b z) (q D α a b y) (J D α a b (N ω)) ∂P else 0
  have hx : 0 ≤ C * (cap D M * fluctScale α β) :=
    mul_nonneg h.nn (mul_nonneg (cap_nn D (zero_le_one.trans hM)) (fluctScale_pos hα h₂ hβ).le)
  have hV (z y : Z) (hy : 0 < y.1) :
      |V z y| ≤ C * (cap D M*fluctScale α β) * |q D α a b z| * |q D α a b y| := by
    unfold V
    split
    · next ht =>
        refine (past_link D hN hα h₂ hβ ha hb hM hlim (r:=(y.1,y.2.1))
          hy.le ht (delta_meas hm _ _) (delta_four hf _ _)
          (mul_nonneg (mul_nonneg h.nn (abs_nonneg _)) (abs_nonneg _)) (h.triple _ _)).trans_eq ?_
        ring
    · rw [abs_zero]
      positivity
  have he := two_link_bound D hα h₂ hβ ha.le hM hlim hx V hV
  unfold tripleCost
  refine le_trans (le_of_eq ?_) (he.trans_eq (by ring))
  apply congrArg abs
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with y
  unfold V
  split
  · rfl
  · next hy => rw [kernel_zero D z y hy,zero_mul,zero_mul]

end NonlinearEW.Sharp.Expansion
