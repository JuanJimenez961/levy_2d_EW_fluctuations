import NonlinearEW.OrderedPin

/-!
# Deterministic acceptance and the auxiliary exponential marks

A path that passes every pinned cost test below a common mark threshold
contributes at least the corresponding product probability to the
admissibility mask. The property is stable under concatenating another
block accepted from the last point on the initial path.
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

def markLimit (τ b : ℝ) := Real.exp (b/(2*τ))

def passRate (τ b : ℝ) := 1 - Real.exp (-(markLimit τ b))

lemma markLimit_pos (τ b : ℝ) : 0 < markLimit τ b := Real.exp_pos _

lemma passRate_pos (τ b : ℝ) : 0 < passRate τ b :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (markLimit_pos ..)))

lemma passRate_le (τ b : ℝ) : passRate τ b ≤ 1 := sub_le_self _ (Real.exp_pos _).le

def Accepted (n : ℕ) (τ M β b t : ℝ) (p : Path Plane) :=
  ∀ E : Row, (∀ i < n, E i ∈ Ioo 0 (markLimit τ b)) →
    ∀ S, 0 ≤ pinned n (survey τ M β t p E) S

lemma Accepted.nil (τ M β b t : ℝ) (p : Path Plane) : Accepted 0 τ M β b t p :=
  fun _ _ _ => by simp [pinned,cost,incoming]

theorem Accepted.concat (h : Accepted k τ M β b t (front k p))
    (h' : Accepted l τ M β b (release k t p) (back k p)) :
    Accepted (k+l) τ M β b t p := by
  intro E hE S
  have h₁ := h E (fun i hi => hE i (by omega)) S
  have h₂ := h' (skip k E) (fun i hi => hE (k+i) (by omega)) (skip k S)
  rw [(pin_congr (survey_front τ M β t k p E) S).2] at h₁
  rw [← survey_back] at h₂
  exact (add_nonneg h₁ h₂).trans (pinned_super ..)

theorem Accepted.check (h : Accepted n τ M β b t p)
    (hE : ∀ i < n, E i ∈ Ioo 0 (markLimit τ b)) :
    checkPath .point n τ M t (clockRow p) (sizeRow β p) E = 1 := by
  refine Positive.flag_one (fun J _ => ?_)
  rw [Positive.score,← (pin_congr (survey_coords τ M β t n p E) (Positive.bits J)).2]
  exact h E hE _

theorem Accepted.probability (h : Accepted n τ M β b t p) :
    passRate τ b ^ (n+1) ≤ atomChi .point τ M t β n p := by
  have hχ := Positive.chi_nonneg .point n τ M t (clockRow p) (sizeRow β p)
  refine (ENNReal.ofReal_le_ofReal_iff hχ).mp ?_
  let f := (Iio (markLimit τ b)).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator measurableSet_Iio
  have hm : (∫⁻ z, f z ∂marks) = ENNReal.ofReal (passRate τ b) := by
    rw [show f = _ from rfl,lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul,
      Positive.marks_below_eq (markLimit_pos _ _).le]
    rfl
  rw [ENNReal.ofReal_pow (passRate_pos _ _).le,← hm,← Positive.row_product (n+1) hf,
    Positive.chi,ofReal_integral_eq_lintegral_ofReal (Positive.integrable_checkPath ..)
      (ae_of_all _ fun _ => (Positive.flag_mem _ _).1)]
  apply lintegral_mono_ae
  filter_upwards [row_ae (n+1) marks_ae] with E he
  by_cases hh : ∀ i < n+1, E i < markLimit τ b
  · rw [h.check (fun i hi => ⟨he _ (Nat.lt_succ_of_lt hi),hh _ (Nat.lt_succ_of_lt hi)⟩),
      ENNReal.ofReal_one]
    exact (Finset.prod_eq_one fun i hi => indicator_of_mem
      (show E i ∈ Iio (markLimit τ b) from hh i (Finset.mem_range.mp hi)) _).le
  push Not at hh
  obtain ⟨i,hi,hi'⟩ := hh
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) (show f (E i) = 0 from
    indicator_of_notMem (show E i ∉ Iio (markLimit τ b) from not_lt.mpr hi') _)]
  exact bot_le

theorem picked_le_head {n : ℕ} (P : Positive.Path) {S : Bits} (h : picked (n+1) S) :
    incoming (n+1) P S ≤ (P 0).1 := by
  cases hs : S 0
  · have he : picked n (rest S) := by simpa [picked,hs] using h
    simp [incoming,hs,he]
  · simp [incoming,hs]

theorem relaxed_accept {P : Positive.Path} {c : ℝ}
    (h : Strict n τ M b u v)
    (hx : ∀ i < n, (P (i+1)).1 ≤ vertical τ 1 (innerGap u i) + (c+b))
    (hy : ∀ i < n+1, vertical τ M (v i) + c ≤ (P i).2)
    (h₀ : (P 0).1 ≤ c + 2*b) (S : Bits) : 0 ≤ pinned (n+1) P S := by
  cases hs : picked (n+1) S
  · rw [pinned,Positive.cost_empty _ hs,Positive.incoming_empty _ hs,sub_zero]
  have h₁ := Positive.cost_compare (p:=marginPath τ M b (innerGap u) v)
    (q:=P) (n:=n+1) (a:=c+2*b) (c:=c+2*b)
    (fun i hi => by
      rw [Positive.marginPath_gap]
      linarith [hx i (Nat.lt_of_succ_lt_succ hi)])
    (fun i hi => by
      rw [Positive.marginPath_size]
      linarith [hy i hi]) S
  rw [ite_eq_left hs,sub_self,mul_zero,zero_add] at h₁
  exact sub_nonneg.mpr ((picked_le_head P hs).trans (h₀.trans <|
    (le_add_of_nonneg_left (Positive.le_best_iff.mp h.valid S hs)).trans h₁))

end NonlinearEW.Ordered
