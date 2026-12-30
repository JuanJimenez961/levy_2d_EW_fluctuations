import NonlinearEW.SobolevLimit

/-!
# The normalized stable noise in local negative Sobolev space

Space-time has the time coordinate first. We use Lebesgue measure on the
half-space by extending the integrand by zero to nonpositive times. The
localized integrand is precisely χ(z)δ_z and its pairing with every
Schwartz function is χ(z)ψ(z). Both convergence for an arbitrary
localization and convergence in the closed local space are obtained.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open NonlinearEW.Hilbert

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

def spaceTimeEquiv : SpaceTime 2 ≃ᵐ Space3 :=
  (MeasurableEquiv.piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

lemma spaceTime_volume : MeasurePreserving spaceTimeEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm

@[simp] lemma spaceTime_time (z : SpaceTime 2) : spaceTimeEquiv z 0 = z.1 := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 0 z.1 z.2 0 = _
  simp

@[simp] lemma spaceTime_space (z : SpaceTime 2) (i : Fin 2) :
    spaceTimeEquiv z i.succ = z.2 i := by
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 0 z.1 z.2 i.succ = _
  simp

def halfSpace : Set (SpaceTime 2) := {z | 0 < z.1}

lemma measurable_halfSpace : MeasurableSet halfSpace :=
  measurableSet_lt measurable_const measurable_fst

def noiseWeight (φ : Cutoff Space3) : Test 2 where
  val := halfSpace.indicator (φ.val ∘ spaceTimeEquiv)
  meas := (φ.smooth.continuous.measurable.comp spaceTimeEquiv.measurable).indicator
    measurable_halfSpace
  int := ((spaceTime_volume.integrable_comp φ.int.aestronglyMeasurable).mpr φ.int).indicator
    measurable_halfSpace
  sq := by
    have hi := ((spaceTime_volume.integrable_comp φ.sq.aestronglyMeasurable).mpr φ.sq).indicator
      measurable_halfSpace
    refine hi.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ halfSpace <;> simp [hz]

variable {q : ℝ}

lemma dim_three (hq : 3/2 < q) : (Module.finrank ℝ Space3 : ℝ) < 2*q := by
  rw [finrank_euclideanSpace, Fintype.card_fin]
  push_cast
  linarith

/-- Localized noise as a deterministic negative-Sobolev-valued integrand. -/
def noiseInput (hq : 3/2 < q) (φ : Cutoff Space3) : Input 2 H^{-q}(Space3) where
  val z := (noiseWeight φ).val z • pointMass (dim_three hq) (spaceTimeEquiv z)
  meas := (noiseWeight φ).meas.smul
    ((pointMass_continuous (dim_three hq)).measurable.comp spaceTimeEquiv.measurable)
  int := by
    have hm : Measurable (fun z => (noiseWeight φ).val z •
        pointMass (dim_three hq) (spaceTimeEquiv z)) := (noiseWeight φ).meas.smul
      ((pointMass_continuous (dim_three hq)).measurable.comp spaceTimeEquiv.measurable)
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    simp_rw [norm_smul,pointMass_norm (dim_three hq)]
    exact (noiseWeight φ).int.norm.mul_const _
  sq := by
    simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,pointMass_norm (dim_three hq)]
    exact (noiseWeight φ).sq.mul_const _

@[simp] lemma test_noiseInput (hq : 3/2 < q) (φ : Cutoff Space3) (z : SpaceTime 2)
    (ψ : 𝓢(Space3,ℂ)) : test (-q) ψ ((noiseInput hq φ).val z) =
      (noiseWeight φ).val z • ψ (spaceTimeEquiv z) := by
  change test (-q) ψ ((noiseWeight φ).val z • pointMass (dim_three hq) (spaceTimeEquiv z)) = _
  rw [map_smul, test_apply, pointMass_apply]

lemma noise_projection (hq : 3/2 < q) (φ : Cutoff Space3) (ψ : 𝓢(Space3,ℂ)) (z : SpaceTime 2) :
    ((noiseInput hq φ).project (realTest (-q) ψ)).val z =
      if 0 < z.1 then φ.val (spaceTimeEquiv z) * (ψ (spaceTimeEquiv z)).re else 0 := by
  rw [Input.project_val, realTest, ContinuousLinearMap.comp_apply, test_noiseInput, map_smul]
  by_cases hz : 0 < z.1 <;> simp [noiseWeight,halfSpace,hz]

theorem noise_compatible (hq : 3/2 < q) (z : SpaceTime 2) :
    (fun j => (noiseInput hq (window Space3 j)).val z) ∈ localSet Space3 (-q) := by
  apply (localSet_iff _).mpr
  intro j ψ
  rw [test_noiseInput,test_noiseInput,Cutoff.times_apply,smul_smul]
  by_cases hz : 0 < z.1
  · simp only [noiseWeight, indicator_of_mem (show z ∈ halfSpace from hz), comp_apply]
    rw [mul_comm,window_absorb]
  · simp [noiseWeight,halfSpace,hz]

variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin 2 → ℝ))} [∀ n, IsSFiniteKernel (N n)]

/-- Convergence in the global negative Sobolev norm after *any* smooth compact localization. -/
theorem localized_noise_limit (hq : 3/2 < q) (φ : Cutoff Space3)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2)) :
    ∃ (X : (n : ℕ) → Ω n → H^{-q}(Space3)) (ν : ProbabilityMeasure H^{-q}(Space3)),
      (∀ n, Hilbert.IsIntegral (noiseInput hq φ) (α n) (N n) (P n) (X n)) ∧
      IsGaussian (ν : Measure H^{-q}(Space3)) ∧ WhiteLaw (noiseInput hq φ) ν ∧
      TendstoInDistribution X atTop id P (ν : Measure H^{-q}(Space3)) :=
  Hilbert.exists_integrals_gaussian_limit (noiseInput hq φ) hN ha h₂ ht

/-- The full noise convergence in H^{-q}_loc(ℝ³), q > 3/2. -/
theorem local_noise_limit (hq : 3/2 < q)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2)) :
    ∃ (X : (n : ℕ) → Ω n → Local Space3 (-q)) (ν : ProbabilityMeasure (Local Space3 (-q))),
      (∀ j n, Hilbert.IsIntegral (noiseInput hq (window Space3 j)) (α n)
        (N n) (P n) (fun ω => (X n ω).val j)) ∧
      FamilyLaw (fun j => noiseInput hq (window Space3 j))
        ((ν : Measure (Local Space3 (-q))).map Subtype.val) ∧
      TendstoInDistribution X atTop id P (ν : Measure (Local Space3 (-q))) :=
  exists_local_limit _ (noise_compatible hq) hN ha h₂ ht

end NonlinearEW.Sobolev
