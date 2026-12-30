import NonlinearEW.PointSpace

/-! Expected cost at one time. -/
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
variable {k : ℕ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
  (hH : 0 < H) (hR : 0 < R) (hs : s ∈ Ioo 0 t)
  (hb : invLevel k ≤ Stein.cutoff α / (fluctScale α β * H))

def rate (P : Measure Ω) (N : Kernel Ω (Jump 2)) (α β a t : ℝ) (x : Space 2) (s : ℝ) :=
  ∫ ω, ∫ v, gain N α β a t x s ω v ∂volume.prod (levyMeasure α) ∂P

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma rate_nn (P : Measure Ω) (N : Kernel Ω (Jump 2)) (α β a t : ℝ) (x : Space 2) (s : ℝ) :
    0 ≤ rate P N α β a t x s :=
  integral_nonneg fun ω => integral_nonneg fun v =>
    Root.weight_nn (α:=α) (t:=t) (N:=N) (j:=jump α β a t x) (ω,s,v)

def cutScore (P : Measure Ω) (N : Kernel Ω (Jump 2)) (α β a t : ℝ) (x : Space 2) :=
  ∫ ω, Thinning.truncated N α β a (t,x) ω ∂P

include hN hα h₂ hβ hH hR hs hb in
lemma score_integral (x : Space 2)
    (hI : Integrable (fun ω => ∫ v, gain N α β (invLevel k) t x s ω v
      ∂volume.prod (levyMeasure α)) P)
    (hj : ∀ᵐ ω ∂P, Integrable (gain N α β (invLevel k) t x s ω)
      (volume.prod (levyMeasure α))) :
    let X := stepUnit hN hα hβ k hs.1.le
    (cutScore P N α β (invLevel k) t x - 9/R -
      2 * ∫ ω, ∫ y, clip X (t-s) x H (y,ω) ∂volume ∂P) * boost α β (invLevel k) H ≤
      4 * Root.cost R * rate P N α β (invLevel k) t x s := by
  let X := stepUnit hN hα hβ k hs.1.le
  let j := jump α β (invLevel k) t x
  let V := fun ω => before α j s (N ω)
  let C := fun ω => ∫ y, clip X (t-s) x H (y,ω)
  let A := boost α β (invLevel k) H
  have ht := hs.1.trans hs.2
  have ha := admissible hN hα hβ.le (invLevel_pos k) ht x
  have hi : Integrable (fun ω => deficit (V ω)) P :=
    (deficit_identity ha hN hs.1).1.congr ((ha.fixed_time hN s).mono
      fun ω hw => congrArg deficit hw)
  have hv : Integrable (fun ω => |V ω|) P :=
    ((ha.current_int hN s).congr (ha.fixed_time hN s)).abs
  have hc : Integrable C P := (clip_int X (sub_pos.mpr hs.2) hH x).integral_prod_right
  have hf : Integrable (fun ω => deficit (V ω) - 3/R * |V ω|) P :=
    hi.sub (hv.const_mul _)
  have hl : Integrable (fun ω => deficit (V ω) - 3/R * |V ω| - 2 * C ω) P :=
    hf.sub (hc.const_mul _)
  have hr := integral_mono_ae (hl.mul_const A) (hI.const_mul (4*Root.cost R))
    (by
      filter_upwards [score_per_path hN hα h₂ hβ hH hR hs hb x,hj] with ω hω hω'
      exact hω hω')
  rw [integral_mul_const,integral_sub hf (hc.const_mul _),integral_sub hi (hv.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hr
  refine le_trans ?_ hr
  have h₁ : (∫ ω, |V ω| ∂P) ≤ 3 := by
    have h := Root.past_le ha hN hs.1 hs.2.le
    exact h.trans (by linarith [terminal_le hN hα hβ ht x k])
  have h₂' : 3/R * (∫ ω, |V ω| ∂P) ≤ 9/R :=
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3/R)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right (sub_le_sub
    (sub_le_sub (score_le hN hα hβ hs x k) h₂') le_rfl) (boost_nn hH hb)

end Point
end NonlinearEW.Compensator
