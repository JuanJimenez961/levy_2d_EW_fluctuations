import NonlinearEW.ExpansionTilt
import NonlinearEW.SharpSecondThinFourth

/-! The second ordered kernel after removing short time gaps. The two marks determine the length removed. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ}

def delay (α β a b δ : ℝ) (u v : ℝ) :=
  fluctScale α β * mark α a b u * mark α a b v / δ

def kept (α β a b δ : ℝ) (z y : Z) :=
  if delay α β a b δ z.2.2 y.2.2 ≤ z.1-y.1 then K D α β a b z y else 0

lemma split (α β a b δ : ℝ) (z y : Z) :
    kept D α β a b δ z y = 0 ∨ kept D α β a b δ z y = K D α β a b z y := by
  unfold kept
  split_ifs <;> simp

lemma kept_le (α β a b δ : ℝ) (z y : Z) :
    |kept D α β a b δ z y| ≤ |K D α β a b z y| := by
  rcases split D α β a b δ z y with h|h <;> simp [h]

lemma kept_meas (α β a b δ : ℝ) : Measurable (uncurry (kept D α β a b δ)) := by
  have hm : Measurable fun w : Z × Z => delay α β a b δ w.1.2.2 w.2.2.2 :=
    (((mark_meas α a b).comp measurable_fst.snd.snd).const_mul _ |>.mul
      ((mark_meas α a b).comp measurable_snd.snd.snd)).div_const _
  exact Measurable.ite
    (measurableSet_le hm (measurable_fst.fst.sub measurable_snd.fst))
    (K_meas D α β a b) measurable_const

include hα h₂ hβ ha hb in
lemma kept_pair (δ : ℝ) : Pair α (kept D α β a b δ) := by
  have h := K_pair D hα h₂ hβ.le ha hb
  refine ⟨kept_meas D ..,fun z y hz => ?_,
    h.integ.norm.mono' ?_ ?_⟩
  · rcases split D α β a b δ z y with hl|hl
    · exact hl
    · exact hl.trans (h.before z y hz)
  · exact (kept_meas D ..).aestronglyMeasurable
  · exact ae_of_all _ fun w => kept_le D α β a b δ w.1 w.2

lemma heat_bound {s : ℝ} (hs : 0 < s) (x y : Space 2) :
    (heat s x y).toReal ≤ 1/s := by
  have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Positive.planar_heat_le hs x y)
  rw [one_div]
  rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)] at hw

include hα h₂ hβ in
lemma kept_bound (ha : 0 ≤ a) (b : ℝ) (hδ : 0 < δ) (z y : Z) :
    |kept D α β a b δ z y| ≤ D.bound * δ := by
  have hD := bound_nn D
  by_cases he : delay α β a b δ z.2.2 y.2.2 ≤ z.1-y.1
  · rw [kept,ite_eq_left he]
    by_cases hy : 0 < y.1 ∧ y.1 < z.1
    · have hgap := sub_pos.mpr hy.2
      rw [K,link,ite_eq_left hy,ENNReal.toReal_mul,mark_weight hα h₂ hβ ha,abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (fluctScale_pos hα h₂ hβ).le
          (mark_nn hα h₂ ha _ _)) ENNReal.toReal_nonneg)]
      have hw := mark_nn hα h₂ ha b y.2.2
      have hz := mark_nn hα h₂ ha b z.2.2
      have hs := fluctScale_pos hα h₂ hβ
      refine (mul_le_mul (q_bound D hα h₂ ha b z)
        (mul_le_mul_of_nonneg_left (heat_bound hgap _ _) (by positivity))
        (by positivity) (by positivity)).trans ?_
      rw [delay,div_le_iff₀ hδ] at he
      field_simp
      linarith only [mul_le_mul_of_nonneg_left he hD]
    · simp [K,link,hy,mul_nonneg hD hδ.le]
  · rw [kept,ite_eq_right he,abs_zero]
    positivity

end NonlinearEW.Sharp.Expansion
