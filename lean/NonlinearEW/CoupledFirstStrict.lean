import NonlinearEW.CoupledFirstKernel

/-!
# The one-vertex restriction

Only the size constraint survives when there are no internal gaps.
The equal time intervals tile the horizon outside a finite null set.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}

def cap (α L b : ℝ) := fromLog (2-α) L (2*b)

lemma large_pos (h : Setup α β κ L b) : 0 < L :=
  pos_of_mul_pos_right h.cap_pos h.beta.le

lemma cap_pos (h : Setup α β κ L b) : 0 < cap α L b :=
  fromLog_pos (large_pos h) _ _

lemma cap_le (h : Setup α β κ L b) : cap α L b ≤ L :=
  mul_le_of_le_one_right (large_pos h).le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) h.margin) h.tau.le)))

lemma zero_strict {u v : Row} {τ M b : ℝ} :
    Strict 0 τ M b u v ↔ 2*b ≤ vertical τ M (v 0) := by
  refine ⟨fun h => h.sizes 0 (by decide),fun h => ⟨by simp,?_,?_⟩⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  · rw [le_best_iff]
    intro s hs
    simp [picked] at hs
    simpa [Positive.cost,hs,incoming,marginPath] using sub_nonneg.mpr h

lemma retained_zero (h : Setup α β κ L b) (p : Path) (l r : ℝ)
    (hp : 0 < (p 0).2.2) :
    retained 0 (2-α) (β*L) b l r (clockRow p) (sizeRow β p) ↔
      (p 0).1 ∈ Ioo l r ∧ (p 0).2.2 ≤ cap α L b := by
  have hw : withinCell (0+1) l r (clockRow p) ↔ (p 0).1 ∈ Ioo l r := by
    refine ⟨fun hw => hw 0 (by decide),fun hw i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hw
  rw [retained,hw,zero_strict]
  have hv : vertical (2-α) (β*L) (sizeRow β p 0) = vertical (2-α) L (p 0).2.2 := by
    rw [sizeRow,vertical,vertical,mul_div_mul_left _ _ h.beta.ne']
  rw [hv]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hx
    calc
      _ = fromLog (2-α) L (vertical (2-α) L (p 0).2.2) :=
        (fromLog_vertical h.tau (large_pos h) hp).symm
      _ ≤ _ := by
        unfold cap fromLog
        have := h.tau
        have := large_pos h
        gcongr
  · intro hx
    refine (vertical_fromLog h.tau (large_pos h) (2*b)).symm.le.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (div_pos (large_pos h) (cap_pos h))
      (div_le_div_of_nonneg_left (large_pos h).le hp hx)) h.tau.le

lemma strict_zero (h : Setup α β κ L b) (B : Test 2) (l r : ℝ) (p : Path) :
    strictKernel (2-α) β L b l r B.val 0 p =
      if (p 0).1 ∈ Ioo l r then β * clipped B (cap α L b) (p 0) else 0 := by
  have hi : innerProduct β L 0 p = weight β 0 L (p 0).2.2 := by
    simp [innerProduct,visitWeight,innerHeat,traceRow]
  by_cases hz : (p 0).2.2 ∈ Ioc 0 (cap α L b)
  · have hL : (p 0).2.2 ∈ Ioc 0 L := ⟨hz.1,hz.2.trans (cap_le h)⟩
    have hr := retained_zero h p l r hz.1
    by_cases ht : (p 0).1 ∈ Ioo l r
    · rw [strictKernel_eq (hr.mpr ⟨ht,hz.2⟩),ite_eq_left ht,hi,weight,indicator_of_mem hL,
        ENNReal.toReal_ofReal (mul_pos h.beta hz.1).le,clipped,indicator_of_mem hz,id_eq]
      ring
    rw [strictKernel_zero (fun h => ht (hr.mp h).1),ite_eq_right ht]
  · have he : strictKernel (2-α) β L b l r B.val 0 p = 0 := by
      by_cases hL : (p 0).2.2 ∈ Ioc 0 L
      · exact strictKernel_zero (fun hr => hz ⟨hL.1,((retained_zero h p l r hL.1).mp hr).2⟩) _
      simp [strictKernel,indicator,hi,weight,hL]
    simp [he,clipped,hz]

lemma grid_cover (ht : 0 ≤ T) (J : ℕ) [NeZero J] (x c : ℝ)
    (hx : x ∈ Ioo 0 T) (hn : ∀ i, x ≠ markTime T J i) :
    (∑ j : Fin J, if x ∈ Ioo (leftTime T j) (rightTime T j) then c else 0) = c := by
  let f (i : ℕ) := if x < markTime T J i then c else 0
  have he (j : Fin J) :
      (if x ∈ Ioo (leftTime T j) (rightTime T j) then c else 0) =
        f (j.val+1) - f j.val := by
    rcases lt_or_gt_of_ne (hn j.val) with h|h
    · have hv := h.trans_le (mark_mono ht J (Nat.le_succ j.val))
      simp [f,leftTime,rightTime,h,hv,h.not_gt]
    · simp [f,leftTime,rightTime,h,h.not_gt]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i),Finset.sum_range_sub]
  simp [f,hx.2,hx.1.not_gt]

lemma grid_path (h : Setup α β κ L b) (ht : 0 ≤ T) (hB : supported T B)
    (J : ℕ) [NeZero J] :
    ∀ᵐ p ∂Ordered.simplex (intensity 2 α) 1 T,
      (∑ j : Fin J, strictKernel (2-α) β L b (leftTime T j) (rightTime T j) B.val 0 p) =
        β * clipped B (cap α L b) (p 0) := by
  have hn : ∀ᵐ z ∂intensity 2 α, ∀ i, z.1 ≠ markTime T J i :=
    ae_all_iff.mpr fun i => Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_ne (volume : Measure ℝ) _)
  filter_upwards [eval_ae hn T,eval_ae (support_ae hB α) T] with p hp hz
  simp_rw [strict_zero h]
  by_cases hx : (p 0).1 ∈ Ioo 0 T
  · exact grid_cover ht J _ _ hx hp
  · simp [clipped,hz hx]

end NonlinearEW.CoupledFirst
