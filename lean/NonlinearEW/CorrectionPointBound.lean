import NonlinearEW.CorrectionRectangle

/-! Pointwise estimate for the integrand of the second mixed moment. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

variable {d e : ℝ → ℝ}

lemma combine {r l k p q x y A B V W U j C R : ℝ}
    (hq : |q| ≤ B*y) (hp : |p| ≤ B*x) (hx : 0 ≤ x) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (hh : r ≤ R)
    (hv : |V| ≤ A*x * |q|) (hw : |W| ≤ A*y * |p|)
    (he : |U-k*j| ≤ C * |p| * |q| * r + |V| + |W| + |k| * (C*(|q|+|p|)))
    (hl : l = 0 ∨ k = l) :
    |l*U - j*l^2| ≤ (C*B*R+A) * (|l| * y * |p| + |l| * x * |q|) +
      (C*B) * ((x+y)*l^2) := by
  rcases hl with hl|rfl
  · simp [hl]
  rw [show k*U - j*k^2 = k*(U-k*j) by ring,abs_mul]
  have hR := hr.trans hh
  have hi : C * |p| * |q| * r ≤ C*B*R*(y * |p| + x * |q|) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hq
      (by positivity : 0 ≤ C * |p|)) hh hr ?_).trans ?_
    · exact mul_nonneg (by positivity) ((abs_nonneg _).trans hq)
    · nlinarith only [show 0 ≤ C*B*R*x * |q| by positivity]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hq hp) hc) (abs_nonneg k)
  refine (mul_le_mul_of_nonneg_left (he.trans
    (add_le_add (add_le_add (add_le_add hi hv) hw) h₁)) (abs_nonneg k)).trans_eq ?_
  rw [← sq_abs k]
  ring

set_option maxHeartbeats 400000 in
lemma point_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)
    (h : Smooth F d e C) (hc : ∀ x, |F x| ≤ 1) :
    let L := kept D α β a b δ
    let J₀ := ∫ ω, F (J D α a b (N ω)) ∂P
    ∀ᵐ v ∂two α,
      |integrand P N α L (q D α a b) (ψlim F) v - J₀ * (L v.1 v.2)^2| ≤
      (C*D.bound*rms D M α β + Vcost D α β M C) * weight0 D L α a b v +
        C*D.bound*((wt α a b v.1 + wt α a b v.2) * (L v.1 v.2)^2) := by
  intro L J₀
  obtain ⟨_,hr,_⟩ := row_ok D hN hα h₂ hβ ha hb hM hlim hδ hd hmax
  have hV := v_cost D hN hα h₂ hβ ha hb hM hlim h hc δ
  have hs := double_abs D hN hα h₂ hβ ha hb hM hlim hδ hd hmax
  have hL := kept_pair D hα h₂ hβ ha hb δ
  unfold two
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr, Measure.quasiMeasurePreserving_snd.ae hr,
    Measure.quasiMeasurePreserving_fst.ae hV, Measure.quasiMeasurePreserving_snd.ae hV]
    with v h₁ h₂' hv hw
  let f := q D α a b
  have hi := impulse_estimate h hc (hs.1.integrable (by norm_num)) h₁.1 h₂'.1
    (J_meas (N:=N) D α a b) (f v.1) (f v.2) (L v.1 v.2 + L v.2 v.1)
  refine combine (q_bound D hα h₂ ha.le b v.2) (q_bound D hα h₂ ha.le b v.1)
    (mark_nn hα h₂ ha.le b v.1.2.2) h.nn (bound_nn D)
    (integral_nonneg fun _ => abs_nonneg _) hs.2 (hv _ _) (hw _ _) hi ?_
  rcases le_total v.1.1 v.2.1 with h₀|h₀
  · exact Or.inl (hL.before _ _ h₀)
  · exact Or.inr (add_eq_left.mpr (hL.before _ _ h₀))

end NonlinearEW.Sharp.Correction
