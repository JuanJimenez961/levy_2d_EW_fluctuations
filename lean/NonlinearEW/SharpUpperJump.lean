import NonlinearEW.SharpUpperExpectation

/-!
# Quantitative bounds for inserting one point in the second term
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

/-- The linear plus quadratic approximation. -/
def approx (α β a b : ℝ) (n : Env) := J D α a b n + R D α β a b n

def jump (α β a b : ℝ) (z : Z) (n : Env) :=
  single α (K D α β a b z) n + single α (fun y => K D α β a b y z) n

def B := (1 + D.bound)^2

lemma B_nn : 0 ≤ B D := sq_nonneg _

lemma approx_meas (α β a b : ℝ) : Measurable fun ω => approx D α β a b (N ω) :=
  (J_meas D _ _ _).add (R_meas D _ _ _ _)

lemma approx_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (fun ω => approx D α β a b (N ω)) P :=
  (J_int D hN hα h₂ ha hb).add (R_int D hN hα h₂ hβ.le ha hb)

lemma jump_meas (α β a b : ℝ) (z : Z) : Measurable fun ω => jump D α β a b z (N ω) :=
  (single_meas α ((K_meas D α β a b).comp (measurable_const.prodMk measurable_id))).add
    (single_meas α ((K_meas D α β a b).comp (measurable_id.prodMk measurable_const)))

lemma jump_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (z : Z) :
    Integrable (fun ω => jump D α β a b z (N ω)) P := by
  have h := K_pair D hα h₂ hβ.le ha hb
  have i₁ := (row_side D hα h₂ ha.le β b z).integ hα hβ.le ha hb (h.row z)
  have i₂ := (col_side D hα h₂ hβ ha.le b z).integ hα hβ.le ha hb (h.col z)
  exact (single_int hN (h.row z) i₁).add (single_int hN (h.col z) i₂)

lemma approx_insert (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (z : Z) :
    ∀ᵐ ω ∂P, approx D α β a b (N ω + Measure.dirac z) =
      approx D α β a b (N ω) + (q D α a b z + jump D α β a b z (N ω)) := by
  have h := K_pair D hα h₂ hβ.le ha hb
  have hi := (col_side D hα h₂ hβ ha.le b z).integ hα hβ.le ha hb (h.col z)
  filter_upwards [h.insert hN z hi,J_insert D hN hα h₂ ha hb] with ω hr hj
  simp only [approx,R,hr,hj z,jump]
  ring

lemma jump_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (z : Z) :
    Power P p (fun ω => jump D α β a b z (N ω))
      (4 * B D * cost α β p D.t * mark α a b z.2.2^p) := by
  have h := K_pair D hα h₂ hβ.le ha hb
  have hr := (row_side D hα h₂ ha.le β b z).power hN hα h₂ hβ.le ha hb hmax hp hp₂ (h.row z)
  have hc := (col_side D hα h₂ hβ ha.le b z).power hN hα h₂ hβ.le ha hb hmax hp hp₂ (h.col z)
  refine (hr.add hc (single_meas _ (h.row z)) (single_meas _ (h.col z))
    (hα.trans hp).le hp₂.le).mono (le_of_eq ?_)
  unfold B
  ring

lemma shift_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (hc : cost α β p D.t ≤ 1/4) (z : Z) :
    Power P p (fun ω => q D α a b z + jump D α β a b z (N ω))
      (4 * B D * mark α a b z.2.2^p) := by
  have h := jump_power D hN hα h₂ hβ ha hb hmax hp hp₂ z
  have hp₀ := zero_lt_one.trans (hα.trans hp)
  have hw := mark_nn hα h₂ ha.le b z.2.2
  have hd := bound_nn D
  have hq : |q D α a b z| ^ p ≤ B D * mark α a b z.2.2 ^ p := by
    refine (Real.rpow_le_rpow (abs_nonneg _) (q_bound D hα h₂ ha.le b z) hp₀.le).trans ?_
    rw [Real.mul_rpow hd hw]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hw p)
    rw [B,← Real.rpow_two]
    exact (Real.rpow_le_rpow hd (le_add_of_nonneg_left zero_le_one) hp₀.le).trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hd) hp₂.le)
  refine ((Power.const P (q D α a b z) p).add h measurable_const
    (jump_meas D _ _ _ _ _) (hα.trans hp).le hp₂.le).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 4 * B D * mark α a b z.2.2^p by positivity [B_nn D])
  linarith

variable {F H : ℝ → ℝ}

lemma jump_pair (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hlim : b ≤ Stein.cutoff α)
    (h : Factors F H C) (z : Z) :
    |∫ ω, jump D α β a b z (N ω) * H (J D α a b (N ω)) ∂P| ≤
      4*C*(contraction D 1 * fluctScale α β * mark α a b z.2.2) := by
  have hk := K_pair D hα h₂ hβ.le ha hb
  have hx := J_meas (N:=N) D α a b
  have hn := h.nn
  have hs (f : Z → ℝ) (hf : Side D α β a b z f) (hm : Measurable f) :
      Integrable (fun ω => single α f (N ω) * H (J D α a b (N ω))) P ∧
      |∫ ω, single α f (N ω) * H (J D α a b (N ω)) ∂P| ≤
        2*C*(contraction D 1 * fluctScale α β * mark α a b z.2.2) := by
    have hi := hf.integ hα hβ.le ha hb hm
    have hc := hf.contract hα h₂ hβ ha.le le_rfl (by simpa using hlim) hm
    exact ⟨product_int (single_int hN hm hi) hx h.mh h.bh,
      (deterministic_pair hN hm hi (q_meas D _ _ _) (q_int D hα h₂ ha hb)
        h.mh h.bh h.deriv_lip hc.1).trans (mul_le_mul_of_nonneg_left hc.2 (by positivity))⟩
  have h₁ := hs _ (row_side D hα h₂ ha.le β b z) (hk.row z)
  have h₂' := hs _ (col_side D hα h₂ hβ ha.le b z) (hk.col z)
  simp only [jump,add_mul,integral_add h₁.1 h₂'.1]
  exact (abs_add_le _ _).trans ((add_le_add h₁.2 h₂'.2).trans_eq (by ring))

end NonlinearEW.Sharp
