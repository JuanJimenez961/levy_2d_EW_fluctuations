import NonlinearEW.PastExcess

/-! Integrate first in the marks. Taking the lower cutoff small enough
recovers the relevant first moment on bounded past values. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe) {H R : ℝ}

def pastCost (H R : ℝ) := 4 * Root.cost R / H

lemma pastCost_pos (hH : 0 < H) (hR : 0 < R) : 0 < pastCost H R :=
  div_pos (mul_pos (by norm_num) (Root.cost_pos hR.le)) hH

theorem localized (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ Stein.cutoff α / H)
    (hm : 1/2 ≤ ∫ z, layer α a H z ∂levyMeasure α) :
    (∫ ω, ∫ q, excess D α β a H R (N ω) q ∂volume ∂P) ≤
      pastCost H R * ∫ ω, |value D α β a (N ω)| ∂P := by
  let j := flowJump D α β a
  have hj := ready D hN hα hβ.le ha
  have he := excess_int D hn hH.le hN hα hβ.le ha R
  have hw : Integrable (Root.weight α D.t N j) (P.prod (intensity 2 α)) :=
    Root.test.gain_integrable hj _
  have hi := layer_int hα h₂ ha hH
  let F := fun ω => ∫ z, Root.weight α D.t N j (ω,z) ∂intensity 2 α
  have hf : Integrable F P := hw.integral_prod_left
  have hv : (∫ ω, F ω ∂P) ≤ ∫ ω, |value D α β a (N ω)| ∂P := by
    unfold F
    rw [← integral_prod _ hw]
    exact (Root.weight_le hj hN D.ht).trans_eq (integral_congr_ae
      ((terminal D hN hα hβ.le ha).mono fun ω h => congrArg abs h))
  refine le_trans (b:=∫ ω, pastCost H R * F ω ∂P) ?_
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hv (pastCost_pos hH hR).le))
  refine integral_mono_ae he.integral_prod_left (hf.const_mul _) ?_
  filter_upwards [he.prod_right_ae,hw.prod_right_ae] with ω hω hω'
  obtain ⟨ii,eq⟩ := Stein.separated (g:=excess D α β a H R (N ω)) hω hi
  have h := integral_mono (ii.mul_const H) (hω'.const_mul (2*Root.cost R))
    (compensated_tail D hn hH hR hα h₂ hβ ha hb N ω)
  rw [integral_mul_const,integral_const_mul,eq] at h
  have hp : 0 ≤ ∫ q, excess D α β a H R (N ω) q := integral_nonneg (excess_nn D _ _ _ _ _ _)
  rw [pastCost,div_mul_eq_mul_div,le_div_iff₀ hH]
  refine le_trans (b:=2 * (((∫ q, excess D α β a H R (N ω) q) *
    (∫ z, layer α a H z ∂levyMeasure α)) * H)) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hp) hH.le]
  · refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    change 2 * (2 * Root.cost R * F ω) = _
    ring

theorem eventually_localized (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hc : 1/2 < (1/H)^(2-α)) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), (∫ ω, ∫ q, excess D α β a H R (N ω) q ∂volume ∂P) ≤
      pastCost H R * ∫ ω, |value D α β a (N ω)| ∂P := by
  have hb : 0 < Stein.cutoff α / H := div_pos (inv_pos.mpr (noiseScale_pos hα h₂)) hH
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
    (layer_limit hα h₂ hH).eventually (lt_mem_nhds hc)] with a ha hb' hm
  exact localized D hn hH hR hN hα h₂ hβ ha (le_of_lt hb') (le_of_lt hm)

end NonlinearEW.Compensator
