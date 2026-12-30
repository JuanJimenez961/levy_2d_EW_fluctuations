import NonlinearEW.OrderedAccept

/-!
# Slack after returning to the physical clock

The unit gap between adjacent logarithmic blocks ensures a uniform
incoming margin. Internal gaps and marks acquire a common logarithmic
shift. The extra deterministic cost, including the fixed terminal time,
is absorbed by taking τ sufficiently small.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive (Row clockRow placeRow sizeRow traceRow descending visitWeight
  strictKernel strictKernel_meas strictKernel_eq strict_support retained
  innerHeat innerProduct innerProduct_finite measurable_heat_at sliceSquare Strict StrictAt
  innerGap vertical)
variable {u v : Row} {r s H : ℝ}
open NonlinearEW.Positive (Bits picked incoming cost pinned height marginPath coords
  lengths lengths_inner checkPath marks rowLaw row_ae marks_ae atomChi)
variable {E : Row} {S : Bits}

def bufferGap (K : ℝ) := Real.exp (-K) - Real.exp (-(K+1))

lemma bufferGap_pos (K : ℝ) : 0 < bufferGap K :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

lemma bufferGap_le (hK : 0 ≤ K) : bufferGap K ≤ 1 :=
  (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))

def Slack (τ b t K : ℝ) := τ * (|Real.log t| + |Real.log (bufferGap K)|) ≤ b/2

theorem slack_eventually (hb : 0 < b) (t K : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝 0, Slack τ b t K := by
  have ht := (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const
    (|Real.log t| + |Real.log (bufferGap K)|)
  rw [zero_mul] at ht
  exact (ht.eventually (ge_mem_nhds (half_pos hb))).mono fun _ h => h

def elevation (τ t a : ℝ) := τ * Real.log (t/a)

lemma elevation_nonneg (hτ : 0 ≤ τ) (ha : 0 < a) (hat : a ≤ t) :
    0 ≤ elevation τ t a :=
  mul_nonneg hτ (Real.log_nonneg ((one_le_div ha).mpr hat))

lemma elevation_size (hM : 0 < M) (ha : 0 < a) (ht : 0 < t) {v : ℝ} (hv : 0 < v) :
    vertical τ M (v/a) + elevation τ t a = vertical τ (t*M) v := by
  rw [vertical,vertical,elevation,← mul_add,← Real.log_mul (by positivity) (by positivity)]
  congr 2
  field_simp

lemma elevation_gap (hτ : 0 < τ) (hb : 0 ≤ b) (ha : 0 < a) (hat : a ≤ t)
    (hs : Slack τ b t K) {d e r : ℝ} (hd : d ∈ Ioc 0 1) (he : e ∈ Ioo 0 (markLimit τ b))
    (hr : a*d ≤ r) :
    height τ r e ≤ vertical τ 1 d + (elevation τ t a+b) := by
  have h₁ : τ * Real.log e ≤ b/2 := by
    have h := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp he.1).mpr he.2.le) hτ.le
    exact h.trans_eq (by field_simp)
  have h₂ : τ * (-Real.log t) ≤ b/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ.le) hs
    exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have ht := ha.trans_le hat
  have hv : 0 ≤ vertical τ 1 d :=
    mul_nonneg hτ.le (Real.log_nonneg ((one_le_div hd.1).mpr hd.2))
  rw [height,mul_max_of_nonneg _ _ hτ.le]
  refine max_le ?_ ?_
  · rw [mul_zero]
    exact add_nonneg hv (add_nonneg (elevation_nonneg hτ.le ha hat) hb)
  have hpos := mul_pos ha hd.1
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log
    (div_pos he.1 (hpos.trans_le hr)) (div_le_div_of_nonneg_left he.1.le hpos hr)) hτ.le).trans ?_
  rw [vertical,elevation,Real.log_div he.1.ne' hpos.ne',Real.log_mul ha.ne' hd.1.ne',
    Real.log_div one_ne_zero hd.1.ne',Real.log_one,Real.log_div ht.ne' ha.ne']
  linarith

lemma incoming_gap (h₁ : r < t-a*Real.exp (-K)) (h₂ : entryTime t a K ≤ s) :
    a * bufferGap K ≤ s-r := by
  unfold bufferGap
  unfold entryTime at h₂
  linarith

theorem block_accepted (hα : 0 < α) (h₂ : α < 2) (ha : 0 < a) (hβ : 0 < β)
    (hM : 0 < M) (hat : a ≤ t) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hs : Slack (2-α) b t K) (h : blockTerm hα ha β M b K t x n p ≠ 0)
    (he : entryTime t a K ≤ s) :
    Accepted (n+1) (2-α) (t*M) β b s p := by
  intro E hE S
  have hτ := sub_pos.mpr h₂
  have hh := (normalized_retained (localCoupling_pos α hβ ha) h).2
  apply relaxed_accept (c:=elevation (2-α) t a) hh _ _ _ S
  · intro i hi
    refine elevation_gap hτ hb ha hat hs (hh.upper hτ hb hi) (hE _ (Nat.succ_lt_succ hi)) ?_
    rw [zoom_gap _ _ _ hi,lag,mul_div_cancel₀ _ ha.ne']
  · intro i hi
    have hp := (active_mark hα ha hβ hM hat h hi).1
    rw [zoom_size _ _ _ _ hi, elevation_size hM ha (ha.trans_le hat) (mul_pos hβ hp)]
    exact le_rfl
  · have hh' := incoming_gap (block_clock hα ha hβ h (Nat.succ_pos _)).2 he
    refine (elevation_gap hτ hb ha hat hs ⟨bufferGap_pos K,bufferGap_le hK⟩
      (hE 0 (Nat.succ_pos _)) hh').trans ?_
    have hx : (2-α)*(-Real.log (bufferGap K)) ≤ b/2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ.le) hs
      exact (neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [vertical,Real.log_div one_ne_zero (bufferGap_pos K).ne',Real.log_one]
    linarith

end NonlinearEW.Ordered
