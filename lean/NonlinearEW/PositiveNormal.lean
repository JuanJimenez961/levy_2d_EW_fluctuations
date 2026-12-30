import NonlinearEW.PositiveNormalStep

/-!
# Normal approximation of a sum of independent variables

The bound is valid with no lower bound on the variance. In particular
a fourth-moment sum bounded by `ε^4` gives a Lipschitz error of order `ε`.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {ι : Type*} {Z : ι → Ω → ℝ} {f : ℝ → ℝ} {ε : ℝ}

theorem integral_abs_le {X : Ω → ℝ} (hx : Integrable X P)
    (h₂ : Integrable (fun ω => X ω ^ 2) P) (hε : 0 < ε) (hv : v P X ≤ ε^2) :
    (∫ ω, |X ω| ∂P) ≤ ε := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  rw [← integral_const_mul]
  refine (integral_mono (hx.abs.const_mul _) ((integrable_const (ε^2)).fun_add h₂) ?_).trans ?_
  · intro ω
    simp only
    nlinarith [sq_nonneg (ε-|X ω|), sq_abs (X ω)]
  · rw [integral_add (integrable_const _) h₂,integral_const,probReal_univ,one_smul]
    unfold v at hv
    nlinarith

theorem lip_diff {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hf : LipschitzWith 1 f) :
    |(∫ ω, f (X ω) ∂P) - (∫ ω, f (Y ω) ∂P)| ≤ ∫ ω, |X ω - Y ω| ∂P := by
  rw [← integral_sub (Stein.lip_int hf hX) (Stein.lip_int hf hY)]
  exact abs_integral_le_integral_abs.trans (integral_mono
    ((Stein.lip_int hf hX).sub (Stein.lip_int hf hY)).abs (hX.sub hY).abs
    (fun _ => Stein.lip hf _ _))

theorem small (hf : LipschitzWith 1 f) (hX : Centered P X)
    (hε : 0 < ε) (hv : v P X ≤ ε^2) :
    |(∫ ω, f (X ω) ∂P) - target (Real.sqrt (v P X)) f| ≤ (1+Stein.m 1)*ε := by
  have hi := lip_diff hX.int (integrable_const (0:ℝ)) hf
  simp only [integral_const,probReal_univ,one_smul,sub_zero] at hi
  have hg := target_lip hf 0 (Real.sqrt (v P X))
  rw [target_zero,zero_sub,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)] at hg
  have hs := Real.sqrt_le_iff.mpr ⟨hε.le,hv⟩
  rw [add_mul,one_mul,mul_comm (Stein.m 1)]
  exact (abs_sub_le _ (f 0) _).trans (add_le_add
    (hi.trans (integral_abs_le hX.int hX.second hε hv))
    (hg.trans (mul_le_mul_of_nonneg_right hs (Stein.m_nonneg _))))

theorem sum_expectation (S : Finset ι) (hZ : ∀ i, Centered P (Z i))
    {F D : ℝ → ℝ} {s : ℝ} (h : Aux s f F D)
    (hs : s^2 = ∑ i ∈ S, v P (Z i)) (hf : LipschitzWith 1 f) :
    (∫ ω, f (∑ i ∈ S, Z i ω) ∂P) - target s f =
      ∑ i ∈ S, (v P (Z i) * (∫ ω, D (∑ j ∈ S, Z j ω) ∂P) -
        ∫ ω, Z i ω * F (∑ j ∈ S, Z j ω) ∂P) := by
  have hX := Centered.sum S (fun i _ => hZ i)
  have h₁ := (h.D_int (P:=P) hX.meas).const_mul (s^2)
  have h₂ := h.XF_int hX.int hX.meas
  have he : target s f = ∫ _ω : Ω, target s f ∂P := by simp
  rw [he,← integral_sub (Stein.lip_int hf hX.int) (integrable_const _)]
  simp_rw [h.equation]
  rw [integral_sub h₁ h₂,integral_const_mul,hs,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← integral_finsetSum _ (fun i _ => h.XF_int (hZ i).int hX.meas)]
  simp only [Finset.sum_mul]

theorem large (S : Finset ι) (hZ : ∀ i, Centered P (Z i)) (hI : iIndepFun Z P)
    (hf : LipschitzWith 1 f) (hε : 0 < ε) {s : ℝ} (hs : 0 < s)
    (hV : s^2 = ∑ i ∈ S, v P (Z i)) :
    |ε*s^2 * ((∫ ω, f (∑ i ∈ S, Z i ω) ∂P) - target s f)| ≤
      2*c * (ε^2 * s^2 + ∑ i ∈ S, q P (Z i)) := by
  classical
  obtain ⟨F,D,h⟩ := aux_exists hf hs
  rw [sum_expectation S hZ h hV hf,Finset.mul_sum]
  conv_rhs => rw [hV,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hm := fun i => (hZ i).meas
  have hY := Centered.sum (S.erase i) (fun j _ => hZ j)
  have hh := h.step_bound hε (hZ i) hY.meas (indep_sum hI hm (Finset.notMem_erase _ _))
  simp only [Finset.sum_erase_add _ _ hi] at hh
  exact hh

def normalConstant := 1 + Stein.m 1 + 4*c

theorem normalConstant_pos : 0 < normalConstant := by
  have := c_pos
  have := Stein.m_nonneg 1
  unfold normalConstant
  positivity

theorem compare (S : Finset ι) (hZ : ∀ i, Centered P (Z i)) (hI : iIndepFun Z P)
    (hf : LipschitzWith 1 f) (hε : 0 < ε) (hQ : (∑ i ∈ S, q P (Z i)) ≤ ε^4) :
    |(∫ ω, f (∑ i ∈ S, Z i ω) ∂P) - target (Real.sqrt (∑ i ∈ S, v P (Z i))) f| ≤
      normalConstant * ε := by
  have hc := c_pos
  have hm := Stein.m_nonneg 1
  by_cases hV : (∑ i ∈ S, v P (Z i)) ≤ ε^2
  · rw [← (Centered.sums_indep hZ hI S).1] at hV ⊢
    exact (small hf (Centered.sum S (fun i _ => hZ i)) hε hV).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hε.le)
  let V := ∑ i ∈ S, v P (Z i)
  have hv : ε^2 < V := lt_of_not_ge hV
  have hs := Real.sqrt_pos_of_pos (lt_trans (by positivity : 0 < ε^2) hv)
  have hs' := Real.sq_sqrt (show 0 ≤ V by exact (sq_nonneg _).trans hv.le)
  have h := large S hZ hI hf hε hs hs'
  rw [abs_mul,abs_of_pos (by positivity : 0 < ε * Real.sqrt V ^ 2)] at h
  apply le_of_mul_le_mul_left _ (show 0 < ε * Real.sqrt V ^ 2 by positivity)
  refine h.trans ?_
  have hq : (∑ i ∈ S, q P (Z i)) ≤ ε^2 * V :=
    hQ.trans (by nlinarith [mul_le_mul_of_nonneg_left hv.le (sq_nonneg ε)])
  rw [hs']
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) (by positivity : 0 ≤ 2*c)).trans ?_
  calc
    _ = ε * V * (4*c*ε) := by ring
    _ ≤ _ := by
      have hp := (sq_nonneg ε).trans hv.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hε.le

end NonlinearEW.Positive.Normal
