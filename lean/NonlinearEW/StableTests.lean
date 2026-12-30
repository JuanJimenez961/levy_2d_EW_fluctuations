import NonlinearEW.SamePoisson
import NonlinearEW.WhiteCoordinates
import LevyIntegration.Algebra.Deterministic
import StablePAM.Solution.MildSmall

/-! The original normalized noise and the integral of the pinned Lévy basis. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete] {α : ℝ}
  {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity d α))
  (ha : 1 < α) (hb : α < 2)

def input (Ω : Type*) (α : ℝ) (B : Test d) : Field d Ω :=
  deterministic (fun y => noiseScale α * test B y)

theorem input_pred (B : Test d) :
    (basis hN ha hb).Predictable (input Ω α B) :=
  (basis hN ha hb).deterministic_predictable (measurable_const.mul (test_meas B))

omit [IsProbabilityMeasure P] [P.IsComplete] [IsSFiniteKernel N] in
theorem input_agrees (B : Test d) (a : ℝ) (ω : Ω) :
    agrees N (raw (jump (input Ω α B)) a) (fun z _ => Joint.mark B α a z) ω := by
  intro z
  change (if a < z.2.2 then noiseScale α * B.val (z.1,z.2.1) * z.2.2 else 0) =
    noiseScale α * B.val (z.1,z.2.1) * (Ioi a).indicator id z.2.2
  by_cases hz : z.2.2 ∈ Ioi a
  · rw [indicator_of_mem hz,ite_eq_left (show a < z.2.2 from hz),id]
  · rw [indicator_of_notMem hz,ite_eq_right (show ¬a < z.2.2 from hz),mul_zero]

theorem test_supp {B : Test d} (ht : future B) (α a : ℝ) :
    supported (fun z _ => Joint.mark B α a z) := by
  intro z hz m
  have hn : z.1 ≤ 0 := le_of_not_gt fun hp => hz ⟨hp,mem_univ _⟩
  simp only [Joint.mark,markAmplitude,ht (z.1,z.2.1) hn,mul_zero,zero_mul]

omit [IsProbabilityMeasure P] [P.IsComplete] [MeasurableSpace Ω] in
theorem input_energy (ha : 1 < α) (hb : α < 2) (B : Test d) (ω : Ω) :
    energy α (input Ω α B) ω ≠ ∞ := by
  let f := fun y => noiseScale α * test B y
  have hm : Measurable f := measurable_const.mul (test_meas B)
  have hi : Integrable f (base d) := (test_int B).const_mul _
  have h₂ : Integrable (fun y => f y ^ 2) (base d) := by
    simpa only [f,mul_pow] using (test_sq B).const_mul (noiseScale α ^ 2)
  have hf : (∫⁻ y, ‖f y‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ := by
    have hh := ((hasFiniteIntegral_def _ _).mp h₂.hasFiniteIntegral).ne
    simp_rw [ENNReal.rpow_two, ← eNorm_pow]
    exact hh
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith : (0:ℝ) ≤ (2-α)/(2-1))
      ((hasFiniteIntegral_def _ _).mp hi.hasFiniteIntegral).ne)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith : (0:ℝ) ≤ (α-1)/(2-1)) hf))
    (lintegral_rpow_interp _ hm.eNorm ha hb)

theorem input_integral {B : Test d} (ht : future B) {X : Ω → ℝ}
    (hX : NonlinearEW.IsIntegral B α N P X) :
    (basis hN ha hb).IsIntegral (input Ω α B) X := by
  refine raw_isIntegral hN ha hb (input_pred hN ha hb B)
    (ae_of_all _ (input_energy ha hb B)) (fun n => ?_) tendsto_invLevel ?_
  · refine finite_of_agrees hN ha hb
      (ae_of_all _ (input_agrees (N:=N) (α:=α) B (invLevel n))) ?_
    have hj := (Joint.one_cut B hN ha (invLevel_pos n)).1
    simpa using ((hasFiniteIntegral_def _ _).mp hj.hasFiniteIntegral).ne
  · have h := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero
      ENNReal.one_ne_top hX.approx
    refine (h.comp inv_right).congr (fun n => ?_) EventuallyEq.rfl
    filter_upwards [(Joint.one_cut B hN ha (invLevel_pos n)).2] with ω hω
    exact hω.2.trans (centered_eq hN ha hb (test_supp ht _ _)
      (input_agrees B (invLevel n) ω)).symm

theorem input_pair {B : Test d} (ht : future B) :
    ∃ X : Ω → ℝ, NonlinearEW.IsIntegral B α N P X ∧
      (basis hN ha hb).IsIntegral (input Ω α B) X ∧
      ∀ u, charFun (P.map X) u = signedCF B α u := by
  obtain ⟨X,hX,hc⟩ := exists_integral B hN ha hb
  exact ⟨X,hX,input_integral hN ha hb ht hX,hc⟩

end NonlinearEW.Transport
