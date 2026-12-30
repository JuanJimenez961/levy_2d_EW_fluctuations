import NonlinearEW.CoupledFirstIdentify

/-!
# Agreement with signed compensated cutoffs

A band bounded away from zero has an ordinary pathwise compensated
integral. This identifies the small-mark L² integral with the limit
used in the definition of the signed stable noise.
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

lemma deterministic_first (hN : SatisfiesMecke N P (intensity 2 α))
    {F : Z → ℝ} (hm : Measurable F) (hi : Integrable F (intensity 2 α))
    (hs : ∀ᵐ z ∂intensity 2 α, z.1 ∉ Ioo 0 T → F z = 0)
    (hl : MemLp (fun p : Path => F (p 0)) 2 (Ordered.simplex (intensity 2 α) 1 T)) :
    ⇑(Ordered.integralL2 hN 1 T (hl.toLp _)) =ᵐ[P]
      fun ω => (∫ z, F z ∂N ω) - ∫ z, F z ∂intensity 2 α := by
  have hd : Ordered.Domain (Ordered.simplex (intensity 2 α) 1 T) (fun p => F (p 0)) :=
    ⟨hm.comp (measurable_pi_apply _),
      ((eval_preserving α T).integrable_comp hm.aestronglyMeasurable).mpr hi.restrict,hl⟩
  let G : Z → ℝ := fun z => if z.1 < T then F z else 0
  have hg : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) hm measurable_const
  have he : G =ᵐ[intensity 2 α] F := by
    filter_upwards [hs] with z hz
    by_cases h : z.1 < T
    · exact ite_eq_left h
    · rw [show G z = 0 from ite_eq_right h,hz fun h' => h h'.2]
  have he' : ∀ᵐ ω ∂P, G =ᵐ[N ω] F := by
    have hx := ae_count_null hN (measurableSet_eq_fun hg hm).compl (ae_iff.mp he)
    exact hx.mono fun _ h => ae_iff.mpr h
  have he'' := (Ordered.integralL2_ae hN hd).trans
    (Ordered.I_succ_ae hN 0 T (fun p => F (p 0)))
  refine he''.trans ?_
  filter_upwards [he'] with ω hω
  change (∫ z, G z ∂N ω) - (∫ z, G z ∂intensity 2 α) = _
  rw [integral_congr_ae hω,integral_congr_ae he]

lemma mark_eq (B : Test 2) (α : ℝ) (hl : 0 < l) (hlL : l ≤ L) (z : Z) :
    (Joint.mark B α l - Joint.mark B α L) z =
      noiseScale α * (clipped B L z - clipped B l z) := by
  simp only [Joint.mark,markAmplitude,clipped,Pi.sub_apply]
  rcases le_or_gt z.2.2 l with h|h
  · by_cases hz : 0 < z.2.2
    · simp [hz,h,h.not_gt,h.trans hlL,(h.trans hlL).not_gt]
    · simp [hz,h.not_gt,(h.trans hlL).not_gt]
  rcases le_or_gt z.2.2 L with h'|h'
  · simp [h,h.not_ge,h',h'.not_gt,hl.trans h]
    ring
  simp [h,h.not_ge,h',h'.not_ge]

theorem band_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (hB : supported T B) (ha : 1 < α) (hb : α < 2) (hl : 0 < l) (hlL : l ≤ L) :
    ⇑(noiseScale α • (smallIntegral hN B T ha hb (hl.trans_le hlL) -
      smallIntegral hN B T ha hb hl)) =ᵐ[P] signedCut B α N l - signedCut B α N L := by
  let F := Joint.mark B α l - Joint.mark B α L
  have hm : Measurable F := (measurable_markAmplitude (B.meas.const_mul _) measurableSet_Ioi).sub
    (measurable_markAmplitude (B.meas.const_mul _) measurableSet_Ioi)
  obtain ⟨hi,hx⟩ := Joint.one_cut B hN ha hl
  obtain ⟨hj,hy⟩ := Joint.one_cut B hN ha (hl.trans_le hlL)
  have hs : ∀ᵐ z ∂intensity 2 α, z.1 ∉ Ioo 0 T → F z = 0 := by
    filter_upwards [support_ae hB α] with z hz h
    simp [F,mark_eq B α hl hlL,clipped,hz h]
  have h₁ := (clipped_square B T ha hb (hl.trans_le hlL)).lp
  have h₂ := (clipped_square B T ha hb hl).lp
  have h₃ := (h₁.sub h₂).const_smul (noiseScale α)
  have he : (fun p : Path => F (p 0)) =ᵐ[Ordered.simplex (intensity 2 α) 1 T]
      noiseScale α • ((fun p : Path => clipped B L (p 0)) -
        fun p : Path => clipped B l (p 0)) :=
    ae_of_all _ fun _ => mark_eq B α hl hlL _
  have hw := h₃.ae_eq he.symm
  have hv := deterministic_first hN hm (hi.sub hj) hs hw
  rw [MemLp.toLp_congr hw h₃ he, MemLp.toLp_const_smul _ (h₁.sub h₂),
    MemLp.toLp_sub h₁ h₂,map_smul,map_sub] at hv
  refine hv.trans ?_
  filter_upwards [hx,hy] with ω hω hω'
  rw [Pi.sub_apply,hω.2,hω'.2]
  unfold F
  erw [integral_sub hω.1 hω'.1,integral_sub hi hj]
  ring

end NonlinearEW.CoupledFirst
