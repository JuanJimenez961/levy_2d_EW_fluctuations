import NonlinearEW.Gram

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology NNReal
noncomputable section
namespace NonlinearEW
namespace Joint

variable {ι : Type*} [Fintype ι] {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}


def mark (B : Test d) (α l : ℝ) :=
  markAmplitude (fun q => noiseScale α * B.val q) (Ioi l)

theorem one_cut (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) {l : ℝ} (hl : 0<l) :
    Integrable (mark B α l) (intensity d α) ∧
    ∀ᵐ ω ∂P, Integrable (mark B α l) (N ω) ∧
      signedCut B α N l ω =
        (∫ z, mark B α l z ∂N ω) - ∫ z, mark B α l z ∂intensity d α := by
  let H := fun (C : Test d) => markAmplitude (C.amplitude α) (Ioi l)
  have hp (C : Test d) : Integrable (H C) (intensity d α) :=
    integrable_markAmplitude (C.amplitude_int α) (integrable_mark_above ha hl)
  have hq (C : Test d) := ae_integrable_deterministic hN
    (measurable_markAmplitude (C.amplitude_meas α) measurableSet_Ioi) (hp C)
  have he : mark B α l = H B - H B.opposite := by
    ext z
    simp only [mark,H,markAmplitude,Pi.sub_apply,Test.amplitude,Test.part,Test.opposite]
    rcases le_total 0 (B.val (z.1,z.2.1)) with h|h
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  rw [he]
  refine ⟨(hp _).sub (hp _),?_⟩
  filter_upwards [hq B,hq B.opposite] with ω h₁ h₂
  refine ⟨h₁.sub h₂,?_⟩
  simp only [Pi.sub_apply]
  erw [integral_sub h₁ h₂,integral_sub (hp B) (hp B.opposite)]
  simp only [signedCut,Pi.sub_apply,cut,detMarkIntegral,compInt,H]
  ring

theorem signedCut_linear (B : ι → Test d) (r : ι → ℝ) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) {l : ℝ} (hl : 0<l) :
    signedCut (combined B r) α N l =ᵐ[P] ∑ i, r i • signedCut (B i) α N l := by
  have he (z) : mark (combined B r) α l z = ∑ i, r i * mark (B i) α l z := by
    simp only [mark,markAmplitude,combined,combo,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint (i : ι) := one_cut (B i) hN ha hl
  filter_upwards [ae_all_iff.mpr (fun i => (hint i).2), (one_cut (combined B r) hN ha hl).2]
    with ω hω hw
  rw [hw.2,Finset.sum_apply]
  simp only [he,Pi.smul_apply,smul_eq_mul,fun i => (hω i).2]
  rw [integral_finsetSum _ (fun i _ => (hω i).1.const_mul (r i)),
    integral_finsetSum _ (fun i _ => (hint i).1.const_mul (r i)),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,integral_const_mul,mul_sub]


theorem integral_linear (B : ι → Test d) (r : ι → ℝ) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) {X : ι → Ω → ℝ} (hX : ∀ i, IsIntegral (B i) α N P (X i)) :
    IsIntegral (combined B r) α N P (fun ω => ∑ i, r i * X i ω) := by
  refine ⟨Finset.measurable_fun_sum _ fun i _ => (hX i).meas.const_mul (r i),
    integrable_finsetSum _ (fun i _ => (hX i).int.const_mul (r i)),?_⟩
  let F := fun (i : ι) (l : ℝ) => r i • (signedCut (B i) α N l - X i)
  have hf (i : ι) : Tendsto (fun l => eLpNorm (F i l) 1 P) (𝓝[>] 0) (𝓝 0) := by
    simp only [F,eLpNorm_const_smul]
    have hh := ENNReal.Tendsto.const_mul (a:=‖r i‖ₑ) (hX i).approx (Or.inr eNorm_ne_top)
    rwa [mul_zero] at hh
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hf i)
  rw [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_sum_le (f:=fun i => F i l) (s:=Finset.univ) le_rfl)
  filter_upwards [signedCut_linear B r hN ha hl] with ω he
  simp only [Pi.sub_apply,he,Finset.sum_apply,F,Pi.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib]

end Joint
end NonlinearEW
