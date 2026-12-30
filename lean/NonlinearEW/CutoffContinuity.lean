import NonlinearEW.CutoffIntegral

/-!
# Continuity of the convolution in the input and the lower endpoint

The same choice of rate gives a Lipschitz constant 1/2 on all the
operators. The cost of removing (0,b] tends to zero uniformly on bounded
sets in the weighted norm.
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

/-- A time weight for which the contraction factor is at most one half. -/
def tilt (α β L p : ℝ) := rate α β L p / p

lemma tilt_pos (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hp : α < p) (hp2 : p < 2) :
    0 < tilt α β L p :=
  div_pos (rate_pos hα hβ hL hp hp2) (zero_lt_one.trans (hα.trans hp))

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma weighted_comm : weighted N P p r T (F-G) = weighted N P p r T (G-F) := by
  rw [← neg_sub,weighted_neg]

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma weighted_triangle (hp : 1 < p) (F G H : Input) :
    weighted N P p r T (F-H) ≤ weighted N P p r T (F-G) + weighted N P p r T (G-H) := by
  simpa only [sub_add_sub_cancel] using
    (weighted_add (F:=F-G) (G:=G-H) (r:=r) (N:=N) (P:=P) (T:=T) hp)

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma ae_of_weighted_zero (hp : 0 < p) (h : weighted N P p r T (F-G) = 0)
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    sample N F q =ᵐ[P] sample N G q := by
  have he := point_bound (F:=F-G) (P:=P) (N:=N) (p:=p) (r:=r) q hq ht
  rw [h,mul_zero] at he
  have h₀ := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp (le_antisymm he zero_le)
  filter_upwards [h₀] with ω hw
  exact sub_eq_zero.mp hw

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma weighted_of_limit {U : ℕ → Input} {B : ℝ≥0∞} (hF : Causal F) (hU : ∀ n, Causal (U n))
    (h : ∀ᶠ n in atTop, weighted N P p r T (U n) ≤ B)
    (he : ∀ q : SpaceTime 2, 0 < q.1 → q.1 ≤ T → ∀ᵐ ω ∂P,
      Tendsto (fun n => sample N (U n) q ω) atTop (𝓝 (sample N F q ω))) :
    weighted N P p r T F ≤ B := by
  refine weighted_le_of_point fun q hq ht => Lp.eLpNorm_le_of_ae_tendsto (u:=atTop)
    (f:=fun n => sample N (U n) q) ?_
    (fun n => ((hU n).sample_meas q).aestronglyMeasurable)
    (hF.sample_meas q).aestronglyMeasurable (he q hq ht)
  filter_upwards [h] with n hn
  exact (point_bound q hq ht).trans (mul_le_mul' le_rfl hn)

theorem K_half (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p (tilt α β L p) T F ≠ ∞) :
    weighted N P p (tilt α β L p) T (K α β b L F) ≤
      ENNReal.ofReal (1/2) * weighted N P p (tilt α β L p) T F := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  rw [← ENNReal.rpow_le_rpow_iff hp0,ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact (contraction hN hα hβ hL hb hbL hp hp2 (tilt_pos hα hβ hL.le hp hp2).le hT hF hf).trans
    (mul_le_mul' (coefficient_half hα hβ hL.le hp hp2 T).le le_rfl)

theorem K_sub_half (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p (tilt α β L p) T F ≠ ∞)
    (hG : Causal G) (hg : weighted N P p (tilt α β L p) T G ≠ ∞) :
    weighted N P p (tilt α β L p) T (K α β b L F - K α β b L G) ≤
      ENNReal.ofReal (1/2) * weighted N P p (tilt α β L p) T (F-G) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  rw [← ENNReal.rpow_le_rpow_iff hp0,ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact (contraction_sub hN hα hβ hL hb hbL hp hp2 (tilt_pos hα hβ hL.le hp hp2).le hT
    hF hf hG hg).trans (mul_le_mul' (coefficient_half hα hβ hL.le hp hp2 T).le le_rfl)

/-- Norm of the omitted integral over marks (0,b]. -/
theorem K_error (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞) :
    weighted N P p r T (K α β 0 L F - K α β b L F) ≤
      (coefficient α β b p r T * weighted N P p r T F ^ p) ^ p⁻¹ := by
  have hL := hb.trans_le hbL
  rw [K_pos hb]
  refine weighted_of_limit (U:=fun n => rawK α β (level L n) L F - rawK α β b L F)
    (hF.K.sub hF.raw) (fun n => hF.raw.sub hF.raw) ?_ ?_
  · filter_upwards [(level_zero L).eventually_lt_const hb] with n hn
    have he (q : SpaceTime 2) (_ : 0 < q.1) (ht : q.1 ≤ T) :=
      raw_interval hN hα hβ (level_pos hL n) hn.le hbL (hα.trans hp) hr hT hF hf q ht
    rw [weighted_congr p r he]
    exact (ENNReal.le_rpow_inv_iff (zero_lt_one.trans (hα.trans hp))).mpr
      (raw_bound hN hα hβ (level_pos hL n) hn.le hp hp2 hr hT hF hf)
  · intro q hq ht
    have he := K_ae hN hα hβ hL (le_refl 0) hL.le hp hp2 hr hT hF hf q hq ht
    simp only [max_eq_right (level_pos hL _).le] at he
    filter_upwards [he] with ω hw
    exact hw.sub_const _

theorem K_limit (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞) :
    Tendsto (fun b => weighted N P p r T (K α β 0 L F - K α β b L F))
      (𝓝[>] 0) (𝓝 0) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  let B := (coefficient α β 1 p r T * weighted N P p r T F ^ p) ^ p⁻¹
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hp0).le
    (ENNReal.mul_ne_top (coefficient_finite α β 1 hp0 hp2 hr hT)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le hf))
  have he := error_zero (div_pos (sub_pos.mpr hp) hp0) B.toReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with b hb
  refine (K_error hN hα hβ hb.1 hb.2 hp hp2 hr hT hF hf).trans_eq ?_
  rw [coefficient_scale hα hβ hb.1.le hp,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hB]

end Cutoff
end NonlinearEW.White
