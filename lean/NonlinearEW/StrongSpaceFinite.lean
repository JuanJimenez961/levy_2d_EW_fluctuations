import NonlinearEW.HilbertTight

/-!
# Exhaustion by finite orthogonal projections inside a dense test space
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Type*} [AddCommGroup S] [Module ℝ S] {T : S →ₗ[ℝ] H}

lemma dense_projections [SecondCountableTopology H] (hT : DenseRange T) :
    ∃ (U : ℕ → Submodule ℝ H) (_ : ∀ i, FiniteDimensional ℝ (U i)),
      (∀ i, U i ≤ LinearMap.range T) ∧ ∀ x : H,
      Tendsto (fun i => (U i).starProjection x) atTop (𝓝 x) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq ↥(LinearMap.range T)
  let f (i : ℕ) := (s i : H)
  have hd : Dense ((LinearMap.range T : Submodule ℝ H) : Set H) := hT
  have hf : DenseRange f := hd.denseRange_val.comp hs continuous_subtype_val
  let U (i : ℕ) := Submodule.span ℝ (f '' Iic i)
  have hU (i) : FiniteDimensional ℝ (U i) :=
    FiniteDimensional.span_of_finite ℝ ((finite_Iic i).image f)
  have hmono : Monotone U := fun i j hij =>
    Submodule.span_mono (image_mono (Iic_subset_Iic.mpr hij))
  refine ⟨U,hU,fun i => Submodule.span_le.mpr ?_,
    fun x => Submodule.starProjection_tendsto_self U hmono x ?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact (s n).property
  have h : range f ⊆ (↑(⨆ i, U i) : Set H) := by
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨i,mem_Iic.mpr le_rfl,rfl⟩)
  intro y _
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe]
  exact closure_mono h (hf y)

variable {U : Submodule ℝ H} [FiniteDimensional ℝ U] {J : Type*} [Fintype J]

lemma finite_parseval (b : OrthonormalBasis J ℝ U) (x : H) :
    ‖U.starProjection x‖ₑ ^ 2 = ∑ j, ‖⟪(b j : H),x⟫‖ₑ ^ 2 := by
  have hh := b.sum_sq_norm_inner_right (U.orthogonalProjectionOnto x)
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hh
  have he := congrArg ENNReal.ofReal hh
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at he
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at he
  exact he.symm

omit [FiniteDimensional ℝ U] in
lemma finite_bessel (b : OrthonormalBasis J ℝ U) (ψ : J → S)
    (hψ : ∀ j, T (ψ j) = (b j : H)) (Z : S →ₗ[ℝ] ℝ) {M : ℝ}
    (hz : ∀ φ, |Z φ| ≤ M * ‖T φ‖) :
    ∑ j, ‖Z (ψ j)‖ₑ ^ 2 ≤ ENNReal.ofReal (M^2) := by
  let a (j : J) := Z (ψ j)
  let w := ∑ j, a j • ψ j
  have he : Z w = ∑ j, (a j)^2 := by
    simp only [w,map_sum,map_smul,smul_eq_mul,pow_two,a]
  have hT : T w = ((∑ j, a j • b j : U) : H) := by
    simp only [w,map_sum,map_smul,hψ,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  have hn : ‖T w‖^2 = Z w := by
    rw [he,hT]
    change ‖∑ j, a j • b j‖^2 = _
    rw [←real_inner_self_eq_norm_sq,b.orthonormal.inner_sum]
    simp [pow_two]
  have hh : Z w ≤ M^2 := by
    have hl := le_trans (le_abs_self _) (hz w)
    nlinarith [sq_nonneg (‖T w‖ - M)]
  have hb := ENNReal.ofReal_le_ofReal hh
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hb
  simpa only [a,Real.eNorm_eq_ofReal_abs,←ENNReal.ofReal_pow (abs_nonneg _),sq_abs] using hb

end NonlinearEW.StrongSpace
