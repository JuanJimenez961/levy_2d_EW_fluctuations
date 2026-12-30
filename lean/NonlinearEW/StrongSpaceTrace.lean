import NonlinearEW.StrongSpaceFinite

/-!
# A dense-projection test for failure of local square integrability
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Type*} [AddCommGroup S] [Module ℝ S] {T : S →ₗ[ℝ] H}

variable {Ω Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure Q}
  {A : Set Ω} {Z : Ω → S →ₗ[ℝ] ℝ} {F : Q → H} {C : ℝ≥0∞} {M : ℝ}
  (hm : ∀ ψ, Measurable fun ω => Z ω ψ)
  (hf : ∀ ψ, Measurable fun q => ⟪T ψ,F q⟫)
  (hC : C ≠ ∞)
  (hz : ∀ ψ, C * (∫⁻ q, ‖⟪T ψ,F q⟫‖ₑ ^ 2 ∂μ) ≤ ∫⁻ ω in A, ‖Z ω ψ‖ₑ ^ 2 ∂P)
  (hb : ∀ ω ∈ A, ∀ φ, |Z ω φ| ≤ M * ‖T φ‖)

include hm hf hC hz hb

omit [IsFiniteMeasure P] in
lemma projection_bound (U : Submodule ℝ H) [FiniteDimensional ℝ U]
    (hu : U ≤ LinearMap.range T) :
    Measurable (fun q => C * ‖U.starProjection (F q)‖ₑ ^ 2) ∧
    (∫⁻ q, C * ‖U.starProjection (F q)‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (M^2) * P A := by
  let b := stdOrthonormalBasis ℝ U
  choose ψ hψ using fun j => (show ∃ φ, T φ = (b j : H) from hu (b j).property)
  have he (q) : ‖U.starProjection (F q)‖ₑ ^ 2 =
      ∑ j, ‖⟪T (ψ j),F q⟫‖ₑ ^ 2 := by
    simp only [hψ,finite_parseval b]
  simp_rw [he]
  have hq (j) : Measurable (fun q => ‖⟪T (ψ j),F q⟫‖ₑ ^ 2) :=
    (hf (ψ j)).eNorm.pow_const _
  have hw (j) : Measurable (fun ω => ‖Z ω (ψ j)‖ₑ ^ 2) :=
    (hm (ψ j)).eNorm.pow_const _
  refine ⟨measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => hq j),?_⟩
  rw [lintegral_const_mul' _ _ hC,lintegral_finsetSum _ (fun j _ => hq j),Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => hz (ψ j))).trans ?_
  rw [←lintegral_finsetSum _ (fun j _ => hw j),←setLIntegral_const]
  exact setLIntegral_mono measurable_const fun ω hω => finite_bessel b ψ hψ (Z ω) (hb ω hω)

/-- If every finite family has its restricted second moments bounded
below in terms of the deterministic kernel, bounded test evaluations on
an event imply a finite Hilbert trace. -/
theorem finite_trace [SecondCountableTopology H] (hT : DenseRange T) (hc : 0 < C) :
    (∫⁻ q, ‖F q‖ₑ ^ 2 ∂μ) ≠ ∞ := by
  obtain ⟨U,hU,htr,ht⟩ := dense_projections hT
  have hp (n : ℕ) := projection_bound hm hf hC hz hb (U n) (htr n)
  have hlim (q) : liminf (fun n => C * ‖(U n).starProjection (F q)‖ₑ ^ 2) atTop =
      C * ‖F q‖ₑ ^ 2 :=
    ((ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp
      (ENNReal.Tendsto.pow (n:=2) (ht (F q)).eNorm)).liminf_eq
  have hh : (∫⁻ q, C * ‖F q‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (M^2) * P A := by
    simp_rw [←hlim]
    refine (lintegral_liminf_le (fun n => (hp n).1)).trans (liminf_le_of_le ?_ ?_)
    · isBoundedDefault
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    exact hn.trans (hp n).2
  intro hinf
  rw [lintegral_const_mul' _ _ hC,hinf,ENNReal.mul_top hc.ne'] at hh
  exact (lt_irrefl _ (hh.trans_lt (by finiteness)))

end NonlinearEW.StrongSpace
