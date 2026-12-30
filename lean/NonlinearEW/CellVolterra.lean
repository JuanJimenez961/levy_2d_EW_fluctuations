import NonlinearEW.CellStability

/-! Dependence on the response in the Lᵖ norm of the marks. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open White White.Cutoff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {p L t : ℝ}

namespace Response
variable (a b : Response α)

def energy (p : ℝ) := ∫⁻ z, a.w z^p ∂levyMeasure α
def gap (p : ℝ) := ∫⁻ z, a.changeW b z^p ∂levyMeasure α

lemma bound (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 ≤ L) (hp : α < p) (hp2 : p < 2)
    (he : a.energy p ≤ ENNReal.ofReal (cap α β L p)) (q : Base) (hq : 0 ≤ q.1) :
    moment N P p a.U q ≤ envelope α β L p q := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have hK := cap_nonneg ha hb hL hp
  have hm := he.trans (ENNReal.ofReal_le_ofReal
    (show cap α β L p ≤ 32 * cap α β L p by linarith))
  have hraw := lintegral_sol_heat_rpow_le hN a.wm a.positive a.total
    (θ:=p-1) (by linarith) (by linarith) (planar hp2)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hK)
    (by simpa only [energy,show 1+(p-1)=p by ring] using hm) q hq
  rw [show 1+(p-1)=p by ring] at hraw
  refine le_trans ?_ hraw
  apply lintegral_mono_ae
  filter_upwards [a.value_eq hN] with ω he
  rw [he, val,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le

/-- The rate in the exponential weight depends only on an upper energy bound.
The constant is independent of the first moments of the responses. -/
theorem stability (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 ≤ L) (hp : α < p) (hp2 : p < 2)
    (he : a.energy p ≤ ENNReal.ofReal (cap α β L p))
    (hf : b.energy p ≤ ENNReal.ofReal (cap α β L p))
    {ε : ℝ} (hε : 0 ≤ ε) (hgap : a.gap b p ≤ ENNReal.ofReal ε)
    (q : Base) (hq : 0 ≤ q.1) :
    moment N P p (a.U-b.U) q ≤
      ENNReal.ofReal (2 * (8*ε*heatMomentCost 2 p (rate α β L p))) * envelope α β L p q := by
  let D := moment N P p (a.U-b.U)
  let W := envelope α β L p
  let K := cap α β L p
  let r := rate α β L p
  let A := heatMomentCost 2 p r
  have hK : 0 ≤ K := cap_nonneg ha hb hL hp
  have hr : 0 < r := rate_pos ha hb hL hp hp2
  have hA : 0 ≤ A := by
    unfold A heatMomentCost
    positivity [Real.Gamma_pos_of_pos (sub_pos.mpr (planar hp2))]
  have hU := a.bound hN ha hb hL hp hp2 he
  have hV := b.bound hN ha hb hL hp hp2 hf
  have hinit (u : Base) (hu : 0 ≤ u.1) : D u ≤ ENNReal.ofReal 4 * W u := by
    refine ((crude_difference a.U_meas (ha.trans hp) hp2 u).trans
      (mul_le_mul' le_rfl (add_le_add (hU u hu) (hV u hu)))).trans_eq ?_
    rw [ENNReal.ofReal_ofNat]
    unfold W
    ring
  have hstep (k : ℝ) (hk : 0 ≤ k)
      (h : ∀ u : Base, 0 ≤ u.1 → D u ≤ ENNReal.ofReal k * W u)
      (u : Base) (hu : 0 ≤ u.1) :
      D u ≤ ENNReal.ofReal (8*ε*A+k/2) * W u := by
    have h₁ := convolution_bound (ha.trans hp) hp2 hr h u
    have h₂ := convolution_bound (k:=1) (D:=moment N P p a.U) (ha.trans hp) hp2 hr
      (fun v hv => by simpa only [ENNReal.ofReal_one,one_mul] using hU v hv) u
    refine (a.step b hN (ha.trans hp) hp2 u hu).trans
      ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' hf h₁) (mul_le_mul' hgap h₂))).trans ?_)
    change 8 * (ENNReal.ofReal K * (ENNReal.ofReal k * (ENNReal.ofReal A * W u)) +
      ENNReal.ofReal ε * (ENNReal.ofReal 1 * (ENNReal.ofReal A * W u))) ≤ _
    calc
      _ = ENNReal.ofReal (8*ε*A+8*K*A*k) * W u := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 8*ε),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 8*K*A),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 8*K), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ENNReal.ofReal_ofNat,ENNReal.ofReal_one]
        ring
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hc : 4*K*A ≤ 1/4 := contract ha hb hL hp hp2
        linarith [mul_le_mul_of_nonneg_right hc hk]
  exact le_of_weighted_iteration (S := {u : Base | 0 ≤ u.1}) D W
    (b := 8*ε*A) (by positivity) (by norm_num) hinit hstep q hq ENNReal.ofReal_ne_top

end Response
end NonlinearEW.Cells
