import NonlinearEW.SharpSecondMarks

/-!
# Variance on a finite interval of marks
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

def varCut (α a : ℝ) := (D.data.o.asTest.variance:ℝ) *
  (noiseScale α^2 * (α/(2-α) * a^(2-α)))

lemma varCut_nn (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) : 0 ≤ varCut D α a := by
  unfold varCut
  positivity [sub_pos.mpr h₂,zero_lt_one.trans hα]

lemma varCut_zero (h₂ : α < 2) : Tendsto (varCut D α) (𝓝[>] 0) (𝓝 0) := by
  have h := (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left
    nhdsWithin_le_nhds).rpow_const (p:=2-α) (Or.inr (sub_pos.mpr h₂).le)
  rw [Real.zero_rpow (sub_pos.mpr h₂).ne'] at h
  simpa only [mul_zero] using! ((h.const_mul (α/(2-α))).const_mul (noiseScale α^2)).const_mul
    (D.data.o.asTest.variance:ℝ)

lemma part_square (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) :
    Integrable (Stein.part D.data.o.asTest α a 2) (intensity 2 α) ∧
      (∫ z, Stein.part D.data.o.asTest α a 2 z ∂intensity 2 α) = varCut D α a := by
  have h := Stein.low_moment (n:=2) hα h₂ ha (by norm_num; exact h₂)
  have he := Stein.separated D.data.o.asTest.sq h.1
  refine ⟨he.1,he.2.trans ?_⟩
  rw [h.2,Nat.cast_ofNat]
  rfl

lemma varCut_full (hα : 1 < α) (h₂ : α < 2) :
    varCut D α (Stein.cutoff α) = D.data.o.asTest.variance :=
  (part_square D hα h₂ (cutoff_pos hα h₂)).2.symm.trans
    (Stein.covariance D.data.o.asTest hα h₂).2

lemma q_square_split (α : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (z : Z) :
    q D α a b z ^ 2 = Stein.part D.data.o.asTest α b 2 z -
      Stein.part D.data.o.asTest α a 2 z := by
  simp only [q,Stein.part,Stein.product,D.kernel,mark,Stein.low,mul_pow,← mul_sub]
  congr 1
  by_cases h : z.2.2 ∈ Ioc a b
  · rw [indicator_of_mem h,indicator_of_mem (show z.2.2 ∈ Ioc 0 b from ⟨ha.trans_lt h.1,h.2⟩),
      indicator_of_notMem (show z.2.2 ∉ Ioc 0 a from fun ha' => not_lt.mpr ha'.2 h.1),sub_zero,mul_pow]
  · have he : z.2.2 ∈ Ioc 0 b ↔ z.2.2 ∈ Ioc 0 a :=
      ⟨fun hz => ⟨hz.1,le_of_not_gt fun h' => h ⟨h',hz.2⟩⟩,fun hz => ⟨hz.1,hz.2.trans hb⟩⟩
    simp [indicator,he,h]

lemma q_square (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (fun z => q D α a b z ^ 2) (intensity 2 α) ∧
      (∫ z, q D α a b z ^ 2 ∂intensity 2 α) = varCut D α b - varCut D α a := by
  have h₁ := part_square D hα h₂ (ha.trans_le hb)
  have h₂' := part_square D hα h₂ ha
  simp_rw [q_square_split D α ha.le hb]
  exact ⟨h₁.1.sub h₂'.1,by rw [integral_sub h₁.1 h₂'.1,h₁.2,h₂'.2]⟩

end NonlinearEW.Sharp
