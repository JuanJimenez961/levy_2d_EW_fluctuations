import NonlinearEW.CutoffOperator

/-!
# Weighted convolution through zero lower mark

Taking the lower limit of measurable functions gives a single version of
the convolution. For a positive lower endpoint the defining sequence is
eventually constant. At zero, the omitted intervals yield a summable
Cauchy modulus at each fixed point.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff
variable {F G : Input} {r : ℝ}

/-- Stochastic convolution of a field with the marked heat kernel. -/
def K (α β b L : ℝ) (F : Input) (q : SpaceTime 2) (n : Env) : ℝ :=
  liminf (fun k => rawK α β (max b (level L k)) L F q n) atTop

lemma Causal.K (hF : Causal F) : Causal (K α β b L F) := by
  refine ⟨Measurable.liminf (fun k =>
    (hF.raw (α:=α) (β:=β) (b:=max b (level L k)) (L:=L)).meas),?_⟩
  intro q z n h
  simp only [Cutoff.K,hF.raw.past q z n h]

lemma K_pos (hb : 0 < b) : K α β b L F = rawK α β b L F := by
  funext q n
  have h : Tendsto (fun k => rawK α β (max b (level L k)) L F q n)
      atTop (𝓝 (rawK α β b L F q n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(level_zero L).eventually_lt_const hb] with k hk
    rw [max_eq_left hk.le]
  exact h.liminf_eq

lemma coefficient_scale (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 ≤ b) (hp : α < p)
    (r T : ℝ) (B : ℝ≥0∞) :
    (coefficient α β b p r T * B) ^ p⁻¹ =
      (coefficient α β 1 p r T * B) ^ p⁻¹ * ENNReal.ofReal (b^((p-α)/p)) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  have he : coefficient α β b p r T * B =
      (coefficient α β 1 p r T * B) * ENNReal.ofReal (b^(p-α)) := by
    unfold coefficient
    rw [Real.one_rpow,mul_one,mul_div_right_comm,ENNReal.ofReal_mul
      (by positivity [zero_lt_one.trans hα,sub_pos.mpr hp])]
    ac_rfl
  rw [he,ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hp0).le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb _) (inv_pos.mpr hp0).le,
    ← Real.rpow_mul hb,div_eq_mul_inv]

/-- An explicit bound for the omitted mark interval. -/
lemma raw_cauchy (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    eLpNorm (sample N (rawK α β a L F) q - sample N (rawK α β b L F) q)
      (ENNReal.ofReal p) P ≤
        factor r q.1 * (coefficient α β 1 p r T * weighted N P p r T F ^ p) ^ p⁻¹ *
          ENNReal.ofReal (b^((p-α)/p)) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  refine (eLpNorm_congr_ae
    (raw_interval hN hα hβ ha hab hb (hα.trans hp) hr hT hF hf q ht)).le.trans ?_
  refine (point_bound (r:=r) q hq ht).trans ?_
  rw [mul_assoc,← coefficient_scale hα hβ (ha.le.trans hab) hp]
  exact mul_le_mul' le_rfl ((ENNReal.le_rpow_inv_iff hp0).mpr
    (raw_bound hN hα hβ ha hab hp hp2 hr hT hF hf))

/-- The defining lower limit is a genuine almost sure limit at every point. -/
theorem K_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    ∀ᵐ ω ∂P, Tendsto (fun k => sample N (rawK α β (max b (level L k)) L F) q ω)
      atTop (𝓝 (sample N (K α β b L F) q ω)) := by
  rcases hb.eq_or_lt with rfl|h
  · have hp0 := zero_lt_one.trans (hα.trans hp)
    let C := factor r q.1 * (coefficient α β 1 p r T * weighted N P p r T F ^ p) ^ p⁻¹
    have hc : C ≠ ∞ := ENNReal.mul_ne_top (factor_ne_top _ _)
      (ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hp0).le (ENNReal.mul_ne_top
        (coefficient_finite α β 1 hp0 hp2 hr hT) (ENNReal.rpow_ne_top_of_nonneg hp0.le hf)))
    have he := ae_geometric (P:=P) (F:=fun b => sample N (rawK α β b L F) q) hL
      (one_le (hα.trans hp)) (div_pos (sub_pos.mpr hp) hp0)
      (ENNReal.toReal_nonneg (a:=C)) (fun b => hF.raw.sample_meas q)
      (fun a b ha hab hb => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
        exact raw_cauchy hN hα hβ ha hab hb hp hp2 hr hT hF hf q hq ht)
    filter_upwards [he] with ω hω
    obtain ⟨l,hl⟩ := hω
    simp only [sample,K,max_eq_right (level_pos hL _).le]
    unfold sample at hl
    rw [hl.liminf_eq]
    exact hl
  · rw [K_pos h]
    apply ae_of_all
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(level_zero L).eventually_lt_const h] with k hk
    rw [max_eq_left hk.le]

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma weighted_le_of_point {B : ℝ≥0∞}
    (h : ∀ q : SpaceTime 2, 0 < q.1 → q.1 ≤ T →
      eLpNorm (sample N F q) (ENNReal.ofReal p) P ≤ factor r q.1 * B) :
    weighted N P p r T F ≤ B := by
  refine iSup_le fun q => (mul_le_mul' le_rfl (h q.val q.property.1 q.property.2)).trans_eq ?_
  rw [← mul_assoc,mul_comm (factor (-r) _),factor_cancel,one_mul]

/-- The manuscript's weighted contraction inequality, with its precise
coefficient, for the operator on any band including (0,L]. -/
theorem contraction (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞) :
    weighted N P p r T (K α β b L F) ^ p ≤
      coefficient α β L p r T * weighted N P p r T F ^ p := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  apply (ENNReal.le_rpow_inv_iff hp0).mp
  apply weighted_le_of_point
  intro q hq ht
  refine Lp.eLpNorm_le_of_ae_tendsto (u:=atTop)
    (f:=fun k => sample N (rawK α β (max b (level L k)) L F) q) ?_
    (fun k => (hF.raw.sample_meas q).aestronglyMeasurable)
    (hF.K.sample_meas q).aestronglyMeasurable
    (K_ae hN hα hβ hL hb hbL hp hp2 hr hT hF hf q hq ht)
  refine Eventually.of_forall fun k => (point_bound (r:=r) q hq ht).trans
    (mul_le_mul' le_rfl ((ENNReal.le_rpow_inv_iff hp0).mpr ?_))
  exact raw_bound hN hα hβ (lt_max_of_lt_right (level_pos hL k))
    (max_le hbL (level_le hL.le k)) hp hp2 hr hT hF hf

/-- Linearity at the zero endpoint follows by convergence of the
finite-band operators, without subtracting divergent first moments. -/
lemma K_sub (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (hG : Causal G) (hg : weighted N P p r T G ≠ ∞)
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    sample N (K α β b L F - K α β b L G) q =ᵐ[P]
      sample N (K α β b L (F-G)) q := by
  have hd := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) (weighted_sub (hα.trans hp))
  have hall (k : ℕ) := raw_sub hN hα hβ (lt_max_of_lt_right (level_pos hL k))
    (max_le hbL (level_le hL.le k)) (hα.trans hp) hr hT hF hf hG hg q ht
  filter_upwards [ae_all_iff.mpr hall,
    K_ae hN hα hβ hL hb hbL hp hp2 hr hT hF hf q hq ht,
    K_ae hN hα hβ hL hb hbL hp hp2 hr hT hG hg q hq ht,
    K_ae hN hα hβ hL hb hbL hp hp2 hr hT (hF.sub hG) hd q hq ht] with ω hw hu hv hd
  exact tendsto_nhds_unique (hu.sub hv) (hd.congr fun k => (hw k).symm)

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma weighted_congr (p r : ℝ) (he : ∀ q : SpaceTime 2, 0 < q.1 → q.1 ≤ T →
    sample N F q =ᵐ[P] sample N G q) : weighted N P p r T F = weighted N P p r T G := by
  unfold weighted
  refine iSup_congr fun q => ?_
  rw [eLpNorm_congr_ae (he q.val q.property.1 q.property.2)]

theorem contraction_sub (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (hG : Causal G) (hg : weighted N P p r T G ≠ ∞) :
    weighted N P p r T (K α β b L F - K α β b L G) ^ p ≤
      coefficient α β L p r T * weighted N P p r T (F-G) ^ p := by
  rw [weighted_congr p r (K_sub hN hα hβ hL hb hbL hp hp2 hr hT hF hf hG hg)]
  exact contraction hN hα hβ hL hb hbL hp hp2 hr hT (hF.sub hG)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) (weighted_sub (hα.trans hp)))

end Cutoff
end NonlinearEW.White
