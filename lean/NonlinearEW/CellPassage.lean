import NonlinearEW.CellApproxLimit
import NonlinearEW.CellTest

/-! The softened solution recovers the original solution at every deterministic point. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open White White.Cutoff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {p L t : ℝ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 < L)

lemma capped_le (L : ℝ) (n : ℕ) : (capped ha hb L n).fn ≤ (smooth ha hb n).fn :=
  fun z => by
    by_cases h : z ∈ Ioc (0:ℝ) L
    · simp [capped,h]
    simpa [capped,h] using (smooth ha hb n).nn z

include hL in
lemma drift_bound (n : ℕ) :
    (smooth ha hb n).drift - (capped ha hb L n).drift ≤ massTop α β L := by
  let f := (smooth ha hb n).fn
  let g := (capped ha hb L n).fn
  have he (z : ℝ) : f z - g z ≤ (weightTop β L z).toReal := by
    rcases le_or_gt z 0 with hz|hz
    · have h : max z 0 = 0 := max_eq_right hz
      simp [f,g,capped,smooth,softened,soft,h,show z ∉ Ioc (0:ℝ) L from fun hx => hz.not_gt hx.1]
    rcases le_or_gt z L with hz'|hz'
    · rw [show g z = f z from indicator_of_mem (show z ∈ Ioc (0:ℝ) L from ⟨hz,hz'⟩) _,sub_self]
      exact ENNReal.toReal_nonneg
    · rw [weightTop,indicator_of_mem (mem_Ioi.mpr hz'), ENNReal.toReal_ofReal (mul_nonneg hb hz.le)]
      exact (sub_le_self _ ((capped ha hb L n).nn z)).trans
        (soft_bound hb (level_pos zero_lt_one n).le α hz.le)
  have hi := lintegral_weightTop ha hb hL
  have hf := hi.trans_ne ENNReal.ofReal_ne_top
  have hm := (measurable_weightTop β L).aemeasurable (μ:=levyMeasure α)
  have h := integral_mono ((smooth ha hb n).fin.sub (capped ha hb L n).fin)
    (integrable_toReal_of_lintegral_ne_top hm hf) he
  simp only [Pi.sub_apply] at h
  rw [integral_sub (smooth ha hb n).fin (capped ha hb L n).fin,
    integral_toReal hm (ae_lt_top (measurable_weightTop β L) hf), hi,
    ENNReal.toReal_ofReal (massTop_nonneg ha hb hL)] at h
  exact h

include hN hL in
lemma smooth_high (n : ℕ) (q : Base) (hq : 0 ≤ q.1) :
    eLpNorm ((fun ω => (smooth ha hb n).val (N ω) q) -
      (fun ω => (capped ha hb L n).val (N ω) q)) 1 P ≤ tail Profile.flat α β L q.1 := by
  have hi := ((smooth ha hb n).real_mean hN q hq).1.sub
    ((capped ha hb L n).real_mean hN q hq).1
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  have hm := (smooth ha hb n).comparison (capped ha hb L n) hN (capped_le ha hb L n) q hq
  refine le_trans (ENNReal.ofReal_le_ofReal (hm.trans
    (mul_le_mul_of_nonneg_left (drift_bound ha hb hL n) (by positivity)))) ?_
  unfold Cutoff.tail
  rw [show (2:ℝ)*q.1*massTop α β L = 2*(massTop α β L*q.1) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, show Profile.flat.size = 1 from rfl,
    ENNReal.ofReal_one,mul_one]

include hN in
theorem smooth_point (hal : α < 2) (q : Base) (hq : 0 ≤ q.1) :
    Tendsto (fun n => eLpNorm ((fun ω => (smooth ha hb n).val (N ω) q) -
        Profile.flat.full N α β q) 1 P) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have h := tail_zero Profile.flat ha β q.1
  have ht := h.add h
  rw [zero_add] at ht
  obtain ⟨L,hL,hεL⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const hε)).exists
  let C := Cutoff.tail Profile.flat α β L q.1
  have hv := ((capped_limit hN ha hb hL hal q hq).add_const C).const_add C
  rw [zero_add] at hv
  filter_upwards [hv.eventually_lt_const hεL] with n hn
  have hu := (Profile.flat.large hN ha hb hL hal q hq).trans (tail_mono Profile.flat ha hb hL q hq le_rfl)
  have he := triangle (P:=P) (fun ω => (smooth ha hb n).val (N ω) q)
    (fun ω => (capped ha hb L n).val (N ω) q) (Profile.flat.full N α β q)
  exact he.trans ((add_le_add (smooth_high hN ha hb hL n q hq)
      ((triangle _ (Profile.flat.bandLimit N α β L q) _).trans
        (add_le_add le_rfl ((eLpNorm_sub_comm _ _ _ _).le.trans hu)))).trans hn.le)

end NonlinearEW.Cells
