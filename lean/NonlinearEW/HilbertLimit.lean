import NonlinearEW.HilbertTight

/-!
# The normalized Hilbert-space noise limit

For each deterministic L¹ ∩ L² input this file obtains a probability law in
the Hilbert space, proves that it is Gaussian, and identifies *all* of its
one-dimensional projections. No Gaussian measure or tightness is an input.
The probability spaces for the noise can change at every row.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {d : ℕ} {α : ℕ → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
  {X : (n : ℕ) → Ω n → H}

/-- Prokhorov extraction and uniqueness, in a form also useful for product spaces. -/
theorem exists_limit_of_tight {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {Y : (n : ℕ) → Ω n → E}
    (hm : ∀ n, Measurable (Y n)) (hT : IsTightMeasureSet (range fun n => (P n).map (Y n)))
    (G : ProbabilityMeasure E → Prop)
    (hG : ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ ν : ProbabilityMeasure E,
      TendstoInDistribution Y l id P (ν : Measure E) → G ν)
    (hu : ∀ ν ν', G ν → G ν' → ν = ν') :
    ∃ ν : ProbabilityMeasure E, G ν ∧ TendstoInDistribution Y atTop id P (ν : Measure E) := by
  let μ (n : ℕ) : ProbabilityMeasure E := ⟨(P n).map (Y n), inferInstance⟩
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine hT.subset ?_
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  have aux (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
      ∃ ν : ProbabilityMeasure E, G ν ∧ Tendsto μ (U : Filter ℕ) (𝓝 ν) := by
    obtain ⟨ν,_,hν : Tendsto μ (U : Filter ℕ) (𝓝 _)⟩ :=
      hc.ultrafilter_le_nhds (U.map μ) (.trans (by simp) (monotone_principal subset_closure))
    refine ⟨ν,hG U hU ν ⟨fun n => (hm n).aemeasurable, aemeasurable_id, ?_⟩,hν⟩
    simpa only [Measure.map_id] using! hν
  obtain ⟨ν,hν,-⟩ := aux (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  refine ⟨ν,hν,fun n => (hm n).aemeasurable, aemeasurable_id, ?_⟩
  have ht : Tendsto μ atTop (𝓝 ν) := by
    refine (Filter.tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_
    obtain ⟨ν',hν',hlim⟩ := aux U hU
    rwa [hu ν' ν hν' hν] at hlim
  simpa only [Measure.map_id] using! ht

/-- Equality of all real linear projections identifies the entire law. -/
theorem ext_projections {μ ν : Measure H} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : H →L[ℝ] ℝ, μ.map L = ν.map L) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply, charFunDual_apply]
  have he := congrArg (fun ρ : Measure ℝ => ∫ t, Complex.exp ((t : ℂ) * Complex.I) ∂ρ) (h L)
  rwa [integral_map L.continuous.measurable.aemeasurable (by fun_prop),
    integral_map L.continuous.measurable.aemeasurable (by fun_prop)] at he

/-- The white-noise integral law. Each projection has variance equal to the
squared L² norm of its deterministic scalar integrand. -/
def WhiteLaw (F : Input d H) (μ : Measure H) : Prop :=
  ∀ L : H →L[ℝ] ℝ, μ.map L = gaussianReal 0 (F.project L).variance

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem WhiteLaw.isGaussian {F : Input d H} {μ : Measure H} (h : WhiteLaw F μ) :
    IsGaussian μ :=
  isGaussian_of_map_eq_gaussianReal fun L => ⟨_,_,h L⟩

theorem WhiteLaw.unique {F : Input d H} {μ ν : Measure H} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : WhiteLaw F μ) (hν : WhiteLaw F ν) : μ = ν :=
  ext_projections fun L => (hμ L).trans (hν L).symm

/-- Weak convergence in the Hilbert norm topology for every choice of versions. -/
theorem gaussian_limit (F : Input d H)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    (hX : ∀ n, IsIntegral F (α n) (N n) (P n) (X n)) :
    ∃ ν : ProbabilityMeasure H, WhiteLaw F (ν : Measure H) ∧
      TendstoInDistribution X atTop id P (ν : Measure H) := by
  refine exists_limit_of_tight (fun n => (hX n).meas) (tight F hN ha h₂ ht hX)
    (fun ν => WhiteLaw F ν) ?_
    (fun _ _ h₁ h₂' => ProbabilityMeasure.toMeasure_injective (h₁.unique h₂'))
  intro l _ hl ν hν L
  have hreal := NonlinearEW.gaussian_limit (F.project L) hN ha h₂ ht
    (fun n => (hX n).project L (hN n) (ha n))
  have hreal' : TendstoInDistribution (fun n => L ∘ X n) l id P
      (gaussianReal 0 (F.project L).variance) :=
    ⟨hreal.forall_aemeasurable,hreal.aemeasurable_limit,hreal.tendsto.mono_left hl⟩
  have he := tendstoInDistribution_unique _ (hν.continuous_comp L.continuous) hreal'
  simpa only [comp_id,Measure.map_id] using he

/-- Existence and convergence from the Mecke equations and deterministic integrability. -/
theorem exists_integrals_gaussian_limit (F : Input d H)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2)) :
    ∃ (X : (n : ℕ) → Ω n → H) (ν : ProbabilityMeasure H),
      (∀ n, IsIntegral F (α n) (N n) (P n) (X n)) ∧
      IsGaussian (ν : Measure H) ∧ WhiteLaw F (ν : Measure H) ∧
      TendstoInDistribution X atTop id P (ν : Measure H) := by
  choose X hX using fun n => exists_integral F (hN n) (ha n) (h₂ n)
  obtain ⟨ν,hν,htν⟩ := gaussian_limit F hN ha h₂ ht hX
  exact ⟨X,ν,hX,hν.isGaussian,hν,htν⟩

end NonlinearEW.Hilbert
