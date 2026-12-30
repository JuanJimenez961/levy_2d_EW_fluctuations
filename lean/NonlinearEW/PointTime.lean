import NonlinearEW.PointSlice

/-! The total expected curvature is bounded by two. -/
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

def goodTime (P : Measure Ω) (N : Kernel Ω (Jump 2)) (α β a t : ℝ) (x : Space 2) (s : ℝ) :=
    Integrable (fun ω => ∫ v, gain N α β a t x s ω v ∂volume.prod (levyMeasure α)) P ∧
    ∀ᵐ ω ∂P, Integrable (gain N α β a t x s ω) (volume.prod (levyMeasure α))

include hN hα hβ in
theorem time_bound (ht : 0 < t) (x : Space 2) (k : ℕ) :
    (∀ᵐ s ∂volume, goodTime P N α β (invLevel k) t x s) ∧
      Integrable (rate P N α β (invLevel k) t x) ∧
        (∫ s, rate P N α β (invLevel k) t x s) ≤ 2 := by
  let ν : Measure (Space 2 × ℝ) := volume.prod (levyMeasure α)
  let a := invLevel k
  let j := jump α β a t x
  let F := Root.weight α t N j
  let f := fun ω s => ∫ v, gain N α β a t x s ω v ∂ν
  have hj := admissible hN hα hβ.le (invLevel_pos k) ht x
  have hi : Integrable F (P.prod (intensity 2 α)) :=
    Root.test.gain_integrable hj _
  have hp : Integrable (fun v : (Ω × ℝ) × Space 2 × ℝ =>
      gain N α β a t x v.1.2 v.1.1 v.2) ((P.prod volume).prod ν) :=
    (measurePreserving_prodAssoc P volume ν).integrable_comp_of_integrable hi
  have hf : Integrable (uncurry f) (P.prod volume) := hp.integral_prod_left
  refine ⟨?_,hf.integral_prod_right,?_⟩
  · filter_upwards [hf.prod_left_ae,Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=P)).quasiMeasurePreserving.ae hp.prod_right_ae)] with s hs hs'
    exact ⟨hs,hs'⟩
  · change (∫ s, ∫ ω, f ω s ∂P ∂volume) ≤ 2
    rw [← integral_integral_swap (f:=f) hf]
    refine le_trans (le_of_eq ?_) ((Root.weight_le hj hN ht).trans
      (terminal_le hN hα hβ ht x k))
    rw [integral_prod _ hi]
    refine integral_congr_ae ?_
    filter_upwards [hi.prod_right_ae] with ω hω
    exact (integral_prod (μ:=volume) (ν:=ν) _ hω).symm

include hN hα h₂ hβ hR hs in
lemma eventually_rate (hd : 0 < δ) (x : Space 2)
    (hi : ∀ k, goodTime P N α β (invLevel k) t x s) :
    ∀ᶠ k in atTop,
      (cutScore P N α β (invLevel k) t x - 9/R - 2*δ) *
        boost α β (invLevel k) (height δ/(t-s)) ≤
          4 * Root.cost R * rate P N α β (invLevel k) t x s := by
  have h := sub_pos.mpr hs.2
  have hh := div_pos (height_pos hd) h
  have hm := div_pos (inv_pos.mpr (noiseScale_pos hα h₂))
    (mul_pos (fluctScale_pos hα h₂ hβ) hh)
  filter_upwards [tendsto_invLevel.eventually_lt_const hm] with k hk
  refine le_trans ?_ (score_integral hN hα h₂ hβ hh hR hs hk.le x (hi k).1 (hi k).2)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (clip_bound _ h hd x)
      (show (0:ℝ) ≤ 2 by norm_num)) _) (boost_nn hh hk.le)

end Point
end NonlinearEW.Compensator
