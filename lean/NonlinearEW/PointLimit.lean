import NonlinearEW.PointTime

/-! After removing the mark cutoff, the exponent of the backward time is 1−α. -/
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

lemma inverse_identity {A r : ℝ} (hA : 0 < A) (hH : 0 < H) :
    A^2 * H * (1/(A * H))^(2-r) = A^r * H^(r-1) := by
  rw [one_div,Real.inv_rpow (by positivity),Real.mul_rpow hA.le hH.le,
    Real.rpow_sub hA,Real.rpow_sub hH,Real.rpow_sub hH,Real.rpow_one,
    Real.rpow_two,Real.rpow_two]
  have ha := Real.rpow_pos_of_pos hA r
  have hb := Real.rpow_pos_of_pos hH r
  field_simp

include hα h₂ hβ hH in
theorem boost_limit :
    Tendsto (fun k => boost α β (invLevel k) H)
      atTop (𝓝 ((fluctScale α β)^α * H^(α-1))) := by
  have ht : Tendsto invLevel atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  have hA := fluctScale_pos hα h₂ hβ
  have h := ((layer_limit hα h₂ (mul_pos hA hH)).comp ht).const_mul ((fluctScale α β)^2*H)
  rw [inverse_identity hA hH] at h
  exact h

def coefficient (P : Measure Ω) (N : Kernel Ω (Jump 2)) [IsSFiniteKernel N] (α β t δ R : ℝ) (x : Space 2) :=
  (Thinning.score P N α β (t,x) - 9/R - 2*δ) * (fluctScale α β)^α * (height δ)^(α-1)

include hN hα h₂ hβ hR hs in
lemma gain_lower (hd : 0 < δ) (x : Space 2)
    (hi : ∀ k, goodTime P N α β (invLevel k) t x s) :
    ENNReal.ofReal (coefficient P N α β t δ R x * (t-s)^(1-α)) ≤
      liminf (fun k => ENNReal.ofReal
        (4 * Root.cost R * rate P N α β (invLevel k) t x s)) atTop := by
  have ht : Tendsto invLevel atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  have h := sub_pos.mpr hs.2
  have hu : Tendsto (fun k => cutScore P N α β (invLevel k) t x)
      atTop (𝓝 (Thinning.score P N α β (t,x))) :=
    (Thinning.score_limit hN hα h₂ hβ.le (q:=(t,x)) (hs.1.trans hs.2)).comp ht
  have hb := boost_limit hα h₂ hβ (div_pos (height_pos hd) h)
  have he := ENNReal.tendsto_ofReal (((hu.sub_const (9/R)).sub_const (2*δ)).mul hb)
  have heq : coefficient P N α β t δ R x * (t-s)^(1-α) =
      (Thinning.score P N α β (t,x) - 9/R - 2*δ) * ((fluctScale α β)^α *
        (height δ/(t-s))^(α-1)) := by
    rw [coefficient,Real.div_rpow (height_pos hd).le h.le,
      show (1:ℝ)-α = -(α-1) by ring,Real.rpow_neg h.le]
    ring
  rw [heq,← he.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_rate hN hα h₂ hβ hR hs hd x hi] with k hk
  exact ENNReal.ofReal_le_ofReal hk

lemma planar_integral (ht : 0 < t) (h₂ : α < 2) (C : ℝ) :
    (∫ s in Ioc 0 t, C * (t-s)^(1-α)) = C * (t^(2-α)/(2-α)) := by
  rw [integral_const_mul,← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_left (fun y => y^(1-α)) t,sub_self,sub_zero,
    integral_rpow (Or.inl (by linarith : -1 < 1 - α)),show 1-α+1=2-α by ring,
    Real.zero_rpow (sub_pos.mpr h₂).ne',sub_zero]

end Point
end NonlinearEW.Compensator
