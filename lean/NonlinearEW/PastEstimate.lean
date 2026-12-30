import NonlinearEW.PastClip

/-! A bound for the full, untruncated field. The two free parameters control
the exceptional set in the past variable and the clipped spatial density. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe) {H R : ℝ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
  (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)

def magnitude (D : Flat.Probe) (N : Kernel Ω (Jump 2)) (P : Measure Ω) (α β : ℝ) :=
  ∫ ω, |D.fluctuation N α β ω| ∂P

include hN hα h₂ hβ hn hH hR in
theorem balance (hc : 1/2 < (1/H)^(2-α)) :
    D.t * (mass D - (mass D/R + fluctScale α β) * (1 + magnitude D N P α β)) ≤
      (∫ q, clipped D N P α β H q) + pastCost H R * magnitude D N P α β := by
  have ht := terminal_abs_limit D hN hα h₂ hβ
  have hu := clip_limit D hN hα hβ hn hH
  have ht₁ := ((tendsto_const_nhds (x:=mass D)).sub
    (((tendsto_const_nhds (x:=(1:ℝ))).add ht).const_mul (mass D/R + fluctScale α β))).const_mul D.t
  have ht₂ := hu.add (ht.const_mul (pastCost H R))
  have hl : Tendsto invLevel atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩
  refine le_of_tendsto_of_tendsto ht₁ ht₂ ?_
  filter_upwards [hl.eventually (eventually_localized D hn hH hR hN hα h₂ hβ hc)] with k hk
  have hi := clip_int D hN hα hβ hn hH (invLevel_pos k)
  have hj := excess_int D hn hH.le hN hα hβ.le (invLevel_pos k) R
  have he : (∫ ω, ∫ q, saved D α β (invLevel k) H R (N ω) q ∂volume ∂P) =
      (∫ ω, ∫ q, clip D α β (invLevel k) H (N ω) q ∂volume ∂P) +
      (∫ ω, ∫ q, excess D α β (invLevel k) H R (N ω) q ∂volume ∂P) := by
    rw [← integral_prod _ hi,← integral_prod _ hj,
      ← integral_prod _ (saved_int D hN hα hβ hn hH (invLevel_pos k) R)]
    exact integral_add hi hj
  exact (averaged D hN hα h₂ hβ hn hH hR k).trans (he.trans_le
    (add_le_add (le_refl _) hk))

end NonlinearEW.Compensator
