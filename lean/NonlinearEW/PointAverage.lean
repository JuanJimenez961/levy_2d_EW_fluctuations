import NonlinearEW.PointScore

/-! Uniform control of the clipped density near the observation point.
The height varies with the time remaining in the convolution. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}

attribute [local irreducible] current before

section
variable (X : Cells.UnitField P)

def clip (t : ℝ) (x : Space 2) (H : ℝ) (v : Space 2 × Ω) :=
  min (X.prod (density t x) v) H

omit [IsProbabilityMeasure P] in
lemma clip_nn (hH : 0 < H) (v : Space 2 × Ω) : 0 ≤ clip X t x H v :=
  le_min (mul_nonneg (density_nn _ _ _) (X.nn _)) hH.le

lemma clip_int (ht : 0 < t) (hH : 0 < H) (x : Space 2) :
    Integrable (clip X t x H) (volume.prod P) := by
  refine (X.prod_integrable _ (measurable_density_at t x) (int_density ht x)).mono'
    (((X.prod_meas _ (measurable_density_at t x)).min measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (clip_nn X hH v)]
  exact min_le_left _ _

theorem clip_bound (ht : 0 < t) (hd : 0 < δ) (x : Space 2) :
    (∫ ω, ∫ y, clip X t x (height δ / t) (y,ω) ∂volume ∂P) ≤ δ := by
  have hi := clip_int X ht (div_pos (height_pos hd) ht) x
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  have hb : (∫ y, δ * density (2*t) x y) = δ := by
    rw [integral_const_mul,integral_density (by positivity),mul_one]
  refine le_trans ?_ hb.le
  refine integral_mono_ae hi.integral_prod_left
    ((int_density (by positivity : 0 < 2*t) x).const_mul δ) ?_
  filter_upwards [hi.prod_right_ae] with y hy
  refine le_trans (le_min ?_ ?_) (clip_density ht hd x y)
  · have h := integral_mono hy ((X.int y).const_mul (density t x y))
      (fun ω => min_le_left _ _)
    rwa [integral_const_mul, X.mean, mul_one] at h
  · have h := integral_mono hy (integrable_const (height δ / t))
      (fun ω => min_le_right _ _)
    rwa [integral_const,probReal_univ,one_smul] at h

end
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (hβ : 0 < β)
include hN hα hβ

lemma mass_eq (hs : s ∈ Ioo 0 t) (x : Space 2) (k : ℕ) :
    let X := stepUnit hN hα hβ k hs.1.le
    ∀ᵐ ω ∂P, Integrable (fun y => X.prod (density (t-s) x) (y,ω)) ∧
      (∫ y, X.prod (density (t-s) x) (y,ω)) =
      1 + before α (jump α β (invLevel k) t x) s (N ω) := by
  let X := stepUnit hN hα hβ k hs.1.le
  have h := sub_pos.mpr hs.2
  have hi := (X.prod_integrable (density (t-s) x) (measurable_density_at _ _)
    (int_density h x)).prod_left_ae
  filter_upwards [hi, intermediate hN hα hβ.le (invLevel_pos k) hs x] with ω hw he
  refine ⟨hw,?_⟩
  rw [he]
  simp only [mul_sub, mul_one]
  have hi' : Integrable (fun y =>
      density (t-s) x y * (Profile.flat.top α β (invLevel k) (N ω) (s,y)).toReal) := hw
  rw [integral_sub hi' (int_density h x),integral_density h,add_sub_cancel]
  rfl

lemma terminal_le (ht : 0 < t) (x : Space 2) (k : ℕ) :
    (∫ ω, |current α (jump α β (invLevel k) t x) t (N ω)| ∂P) ≤ 2 := by
  let X := stepUnit hN hα hβ k ht.le
  have he := (terminal hN hα hβ.le (invLevel_pos k) ht x).mono fun ω h => congrArg abs h
  rw [integral_congr_ae he]
  have hi : Integrable (fun ω => X.val (x,ω) + 1) P :=
    (X.int x).add (integrable_const _)
  refine le_trans (integral_mono ((X.int x).sub (integrable_const (1:ℝ))).abs hi ?_) ?_
  · intro ω
    change |X.val (x,ω) - 1| ≤ X.val (x,ω) + 1
    simpa [abs_of_nonneg (X.nn _)] using abs_sub (X.val (x,ω)) 1
  rw [integral_add (X.int x) (integrable_const _),integral_const,probReal_univ,one_smul,X.mean]
  norm_num

lemma score_le (hs : s ∈ Ioo 0 t) (x : Space 2) (k : ℕ) :
    (∫ ω, Thinning.truncated N α β (invLevel k) (t,x) ω ∂P) ≤
      ∫ ω, deficit (before α (jump α β (invLevel k) t x) s (N ω)) ∂P := by
  have ht := hs.1.trans hs.2
  have hj := admissible hN hα hβ.le (invLevel_pos k) ht x
  refine (integral_mono_ae (Thinning.truncated_int P N α β (invLevel k) (t,x))
    (deficit_identity hj hN ht).1 ?_).trans (earlier_dominates hj hN hs.1 hs.2.le)
  filter_upwards [terminal hN hα hβ.le (invLevel_pos k) ht x] with ω h
  rw [h]
  exact min_le_deficit ENNReal.toReal_nonneg

end Point
end NonlinearEW.Compensator
