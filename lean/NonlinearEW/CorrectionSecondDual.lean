import NonlinearEW.CorrectionImpulse

/-! A mixed second moment as an absolutely convergent deterministic integral. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def integrand (P : Measure Ω) (N : Kernel Ω Z) (α : ℝ) (L : Z → Z → ℝ) (f : Z → ℝ)
    (H : ℝ → ℝ → ℝ) (v : Z × Z) := L v.1 v.2 * impulse P N α L f H v.1 v.2

lemma iMeas (hL : Pair α L) (hf : Measurable f) {H : ℝ → ℝ → ℝ}
    (hm : Measurable (uncurry H)) :
    Measurable (integrand P N α L f H) :=
  hL.meas.mul (impulse_meas hL hf hm)

variable (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α))
  (hm : Measurable F) (h : ∀ x, |F x| ≤ 1) (hf : Measurable f)
  (hr : ∀ᵐ z ∂intensity 2 α, RowOK P N α L C z) (hl : ∀ z y, |L z y| ≤ C)

include hL hN h hr hl in
lemma iBound (k : ℕ) (f : Z → ℝ) :
    ∀ᵐ v ∂(intensity 2 α).prod (intensity 2 α),
      ‖integrand P N α L f (ψ F k) v‖ ≤ |uncurry L v| * rowCost P N α L C := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
    Measure.quasiMeasurePreserving_snd.ae hr] with v hz hy
  rw [integrand,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (impulse_bound hL hN h hl k hz hy f) (abs_nonneg _)

include hL hN h hm hf hr hl in
theorem mixed_square (hi : Integrable f (intensity 2 α))
    (hs : MemLp (fun ω => double α L (N ω)) 2 P) :
    Integrable (integrand P N α L f (ψlim F)) ((intensity 2 α).prod (intensity 2 α)) ∧
    (∫ ω, (double α L (N ω))^2 * F (single α f (N ω)) ∂P) =
    (∫ v, integrand P N α L f (ψlim F) v ∂(intensity 2 α).prod (intensity 2 α)) := by
  let A := fun n ω => double α L (N ω) * ψ F n (single α f (N ω)) (double α L (N ω))
  let B := fun n => integrand P N α L f (ψ F n)
  let μ := (intensity 2 α).prod (intensity 2 α)
  have hi₀ := hL.integ.abs.mul_const (rowCost P N α L C)
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun k => B k v) atTop
      (𝓝 (integrand P N α L f (ψlim F) v)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
      Measure.quasiMeasurePreserving_snd.ae hr] with v hz hy
    exact (impulse_conv hL hN hm h hl hz hy hf).const_mul _
  have hlimB := tendsto_integral_of_dominated_convergence _
    (fun k => (iMeas (P:=P) (N:=N) hL hf (ψ_meas hm k)).aestronglyMeasurable)
    hi₀ (fun k => iBound hL hN h hr hl k f) hlim
  have hiS := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs
  have hj := single_meas (N:=N) α hf
  have hs' := double_meas (N:=N) α hL.meas
  have hlimA : Tendsto (fun n => ∫ ω, A n ω ∂P) atTop
      (𝓝 (∫ ω, (double α L (N ω))^2 * F (single α f (N ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (hs'.mul ((ψ_meas hm n).comp (hj.prodMk hs'))).aestronglyMeasurable) hiS ?_ ?_
    · intro k
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul_of_nonneg_left ((ψ_bound h k _ _).trans (min_le_left _ _))
        (abs_nonneg _)).trans_eq ?_
      rw [← sq,sq_abs]
    · filter_upwards with ω
      rw [sq,mul_assoc,mul_comm (double α L (N ω)) (F _)]
      exact ((clip_conv _).const_mul _).const_mul _
  refine ⟨hi₀.mono' (iMeas hL hf (H:=ψlim F) ((hm.comp measurable_fst).mul
    measurable_snd)).aestronglyMeasurable ?_, tendsto_nhds_unique (hlimA.congr ?_) hlimB⟩
  · filter_upwards [hlim,ae_all_iff.mpr (fun k => iBound hL hN h hr hl k f)] with v hv hu
    exact le_of_tendsto hv.norm (Eventually.of_forall hu)
  · intro n
    have hiB : Integrable (B n) μ := hi₀.mono'
      (iMeas hL hf (ψ_meas hm n)).aestronglyMeasurable (iBound hL hN h hr hl n f)
    rw [integral_prod _ hiB]
    exact mixed_bounded hL hN hf hi (ψ_meas hm n)
      (fun j s => (ψ_bound h n j s).trans (min_le_right _ _))

end NonlinearEW.Sharp.Correction
