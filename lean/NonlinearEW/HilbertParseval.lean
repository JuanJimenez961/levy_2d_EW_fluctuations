import NonlinearEW.HilbertPredictable

/-!
# Predictable second moment by Parseval

The real-valued Mecke estimate is applied to each orthonormal projection.
Tonelli's theorem sums these inequalities with no dimension factor.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} [IsFiniteMeasure P] {N : Kernel Ω (Atom A)} [IsSFiniteKernel N]
  {μ : Measure (Atom A)} [SigmaFinite μ]

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℝ H)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
lemma countable_basis (b : HilbertBasis ι ℝ H) : Countable ι := by
  let U := fun i => {x : H | 0 < ⟪b i,x⟫}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hm (i) : b i ∈ U i := by simp [U,b.orthonormal.norm_eq_one]
  have hc : range b ⊆ ⋃ i, U i := range_subset_iff.mpr fun i => mem_iUnion.mpr ⟨i,hm i⟩
  obtain ⟨S,hS,hsub⟩ := (HereditarilyLindelofSpace.isLindelof _).elim_countable_subcover U ho hc
  apply countable_univ_iff.mp (hS.mono _)
  intro i _
  obtain ⟨j,hj,hji⟩ := mem_iUnion₂.mp (hsub (mem_range_self i))
  have he : j = i := by
    by_contra h
    exact (show 0 < ⟪b j,b i⟫ from hji).ne' (b.orthonormal.inner_eq_zero h)
  exact he ▸ hj

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma parseval (x : H) : ‖x‖ₑ^2 = ∑' i, ‖⟪b i,x⟫‖ₑ^2 := by
  have h : HasSum (fun i => ⟪b i,x⟫^2) (‖x‖^2) := by
    simpa only [fun i => real_inner_comm x (b i),← pow_two,real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner x x
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  exact tsum_congr fun i => by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma coord_le (i : ι) (x : H) : |⟪b i,x⟫| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs,b.orthonormal.norm_eq_one,one_mul] using
    norm_inner_le_norm (𝕜:=ℝ) (b i) x

omit [CompleteSpace H] in
lemma integral_parseval (b : HilbertBasis ι ℝ H) {B : Type*} [MeasurableSpace B]
    {Q : Measure B} {X : B → H} (hm : Measurable X) :
    (∫⁻ z, ‖X z‖ₑ^2 ∂Q) = ∑' i, ∫⁻ z, ‖⟪b i,X z⟫‖ₑ^2 ∂Q := by
  let _ := countable_basis b
  simp_rw [parseval b]
  exact lintegral_tsum (fun i => (((innerSL ℝ (b i)).continuous.measurable.comp hm).eNorm.pow_const
    2).aemeasurable)

end Basis

namespace Jump

variable (G : Jump A H)

lemma second_moment (hM : MeckeOn univ N P μ)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞)
    {M : ℝ} (hb : ∀ z m, ‖G.val z m‖ ≤ M) (hM₀ : 0 ≤ M) :
    (∫⁻ ω, ‖G.compensated μ (N ω)‖ₑ^2 ∂P) ≤
      ∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ^2 ∂μ ∂P := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ H
  have hm := G.sample_meas (N := N)
  rw [← lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable,
    integral_parseval b (G.measurable (N := N)),integral_parseval b hm]
  refine tsum_le_tsum fun i => ?_
  let L := innerSL ℝ (b i)
  let F := G.project L
  have h₁ (z m) : |F.val z m| ≤ ‖G.val z m‖ := coord_le b i _
  have h₂ : (∫⁻ ω, ∫⁻ z, ‖F.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hi (lintegral_mono fun ω => lintegral_mono fun z => ?_)
    rw [Real.eNorm_eq_ofReal_abs,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h₁ _ _)
  have h := lintegral_compInt_sq_le_of_sigmaFinite hM F.meas
    (fun z m => (h₁ z m).trans (hb z m)) hM₀ F.pred h₂
  apply le_trans (le_of_eq (lintegral_congr_ae _)) (h.trans_eq _)
  · filter_upwards [G.projection_ae L hM hi] with ω hω
    exact congrArg (fun a : ℝ => ‖a‖ₑ^2) hω
  · exact (lintegral_prod _ (((L.continuous.measurable.comp hm).eNorm.pow_const
      (2:ℕ)).aemeasurable)).symm

end Jump
end NonlinearEW.Hilbert
