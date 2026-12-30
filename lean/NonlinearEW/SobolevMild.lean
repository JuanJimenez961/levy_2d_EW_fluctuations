import NonlinearEW.SobolevComparison
import NonlinearEW.MildBridge

/-!
# Identification with the predictable mild solution

A version specifies the distribution given by the random function in
every compact window. The pointwise equality with the predictable mild
solution is passed through the spatial variable by Fubini.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β T e r ℓ : ℝ}
  {φ : Cutoff Space2}
  {s : ℝ} {u v : Ω → Space 2 → ℝ}

/-- The normalized predictable mild solution at a fixed time. -/
def mild (N : Kernel Ω Profile.Z) (α β : ℝ) (ht : 0 < T) (ω : Ω) (x : Space 2) :=
  (fluctScale α β)⁻¹ * (predictableSolution α β N (⟨T,ht.le⟩,ω) x - 1)

omit [IsProbabilityMeasure P] in
lemma Version.congr {X Y : Ω → H^{s}(Space2)} (h : Version P φ u X)
    (hm : Measurable Y) (he : X =ᵐ[P] Y) : Version P φ u Y := by
  refine ⟨hm,?_⟩
  filter_upwards [h.rep,he] with ω hω hω'
  rwa [← hω']

omit [IsProbabilityMeasure P] in
lemma Version.density_congr {X : Ω → H^{s}(Space2)} (h : Version P φ u X)
    (he : ∀ᵐ ω ∂P, u ω =ᵐ[volume] v ω) : Version P φ v X := by
  refine ⟨h.meas,?_⟩
  filter_upwards [h.rep,he] with ω hω hω'
  apply hω.congr
  filter_upwards [toPlane_volume.symm.quasiMeasurePreserving.ae hω'] with x hx
  exact congrArg (fun a => Complex.ofReal (φ.val x * a)) hx

lemma normalized_mild (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (ht : 0 < T) :
    ∀ᵐ ω ∂P, normalized N α β T ω =ᵐ[volume] mild N α β ht ω := by
  let D : Flat.Probe := ⟨T,ht,0,measurable_const,integrable_zero _ _ _,0,by simp⟩
  filter_upwards [Flat.spatial_mild_eq D hN ha hβ] with ω hω
  filter_upwards [hω] with x hx
  exact congrArg (fun a => (fluctScale α β)⁻¹ * (a-1)) hx

lemma mild_iff {X : Ω → H^{s}(Space2)} (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (ht : 0 < T) :
    Version P φ (mild N α β ht) X ↔ Version P φ (normalized N α β T) X := by
  have hh := normalized_mild hN ha hβ ht
  exact ⟨fun h => h.density_congr (hh.mono fun _ hx => hx.symm),fun h => h.density_congr hh⟩

omit [IsProbabilityMeasure P] in
lemma version_compatible {X : ℕ → Ω → H^{s}(Space2)}
    (hX : ∀ j, Version P (window Space2 j) u (X j)) :
    ∀ᵐ ω ∂P, (fun j => X j ω) ∈ localSet Space2 s := by
  filter_upwards [ae_all_iff.mpr (fun j => (hX j).rep)] with ω hω
  apply (localSet_iff _).mpr
  intro j ψ
  rw [(hω j).eval,(hω (j+1)).eval]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [spatial,Cutoff.times_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    have he := congrArg Complex.ofReal (window_absorb j x)
    rw [Complex.ofReal_mul] at he
    linear_combination -(ψ x * (u ω x.ofLp : ℂ)) * he)

structure LocalVersion (P : Measure Ω) (u : Ω → Space 2 → ℝ)
    (X : Ω → Local Space2 s) : Prop where
  meas : Measurable X
  window : ∀ j, Version P (Sobolev.window Space2 j) u (fun ω => (X ω).val j)

omit [IsProbabilityMeasure P] in
lemma LocalVersion.unique {X Y : Ω → Local Space2 s} (hX : LocalVersion P u X)
    (hY : LocalVersion P u Y) : X =ᵐ[P] Y := by
  filter_upwards [ae_all_iff.mpr (fun j => (hX.window j).unique (hY.window j))] with ω hω
  exact Subtype.ext (funext hω)

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma LocalVersion.observation {X : Ω → Local Space2 s} {ht : 0 < T}
    (hX : LocalVersion P (mild N α β ht) X) (ψ : CompactTest Space2) :
    ψ.realPair s ∘ X =ᵐ[P] Flat.mildObservation (ψ.probe ht) N α β := by
  filter_upwards [(hX.window ψ.level).rep] with ω hω
  change ψ.realPair s (X ω) = _
  rw [ψ.realPair_eq le_rfl,eval_spatial hω,Flat.mildObservation,div_eq_mul_inv,mul_comm,
    ← integral_const_mul]
  simp only [spatialTest,ψ.times_eq le_rfl,CompactTest.probe,mild]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ = (fluctScale α β)⁻¹ * _
  ring

end Planar
end NonlinearEW.Sobolev
