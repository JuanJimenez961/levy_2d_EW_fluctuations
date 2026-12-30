import NonlinearEW.SobolevHeat
import NonlinearEW.WhiteEW

/-!
# The planar heat convolution in local negative Sobolev space

The localized limiting Gaussian field is identified on compact tests
with the stochastic heat convolution on the same white-noise space as
the scalar EW theorem. No Sobolev tightness assumption is used.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open NonlinearEW.Hilbert

variable {t r : ℝ}

lemma test_ext {d : ℕ} {F G : Test d} (h : ∀ z, F.val z = G.val z) : F = G := by
  cases F
  cases G
  congr 1
  exact funext h

namespace CompactTest

variable (ψ : CompactTest Space2)

lemma bound : ∃ C, ∀ x, ‖ψ.val x‖ ≤ C :=
  ψ.val.continuous.bounded_above_of_compact_support ψ.compact

def probe (ht : 0 < t) : Flat.Probe where
  t := t
  ht := ht
  h x := (ψ.val (toPlane x)).re
  measurable := Complex.continuous_re.measurable.comp (ψ.val.continuous.measurable.comp
    toPlane.measurable)
  integrable := ((toPlane_volume.integrable_comp_emb toPlane.measurableEmbedding).mpr
    ψ.val.integrable).re
  bound := ψ.bound.choose
  bounded _ := (Complex.abs_re_le_norm _).trans (ψ.bound.choose_spec _)

end CompactTest

namespace Planar

lemma heat_compatible (hr : 0 < r) (ht : 0 < t) (z : SpaceTime 2) :
    (fun j => (heatInput hr (window Space2 j) ht).val z) ∈ localSet Space2 (-r) := by
  apply (localSet_iff _).mpr
  intro j ψ
  change test (-r) ψ (heatObs hr _ t z) = test (-r) _ (heatObs hr _ t z)
  rw [test_heatObs,test_heatObs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [profile,Cutoff.times_apply]
  split
  · simp only [slice,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    have he := congrArg Complex.ofReal (window_absorb j x)
    rw [Complex.ofReal_mul] at he
    linear_combination -(ψ x * (kernel (t-z.1) (toPlane z.2) x : ℂ)) * he
  · simp

lemma profile_project (φ : Cutoff Space2) (ht : 0 < t) (z : SpaceTime 2)
    (ψ : CompactTest Space2)
    (hφ : φ.times ψ.val = ψ.val) :
    (∫ x, ψ.val x • profile φ t z x).re = (ψ.probe ht).phi z := by
  have hi : Integrable (fun x => ψ.val x • profile φ t z x) :=
    (profile_int φ t z).bdd_mul ψ.val.continuous.aestronglyMeasurable
      (ae_of_all _ ψ.bound.choose_spec)
  change RCLike.re (∫ x, ψ.val x • profile φ t z x) = _
  rw [← integral_re hi,← toPlane_volume.integral_comp toPlane.measurableEmbedding]
  change _ = if z.1 ∈ Ioo 0 t then evolve (fun x => (ψ.val (toPlane x)).re) (t-z.1) z.2 else 0
  split
  next h =>
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have he : φ.val (toPlane x) * (ψ.val (toPlane x)).re = (ψ.val (toPlane x)).re := by
      have hh := congrArg (fun f : 𝓢(Space2,ℂ) => (f (toPlane x)).re) hφ
      simpa only [Cutoff.times_apply,Complex.smul_re,smul_eq_mul] using hh
    simp only [profile,ite_eq_left h,slice,smul_eq_mul,RCLike.re_to_complex,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change (ψ.val (toPlane x)).re * (φ.val (toPlane x) * density (t-z.1) z.2 x) = _
    rw [mul_comm, mul_right_comm,he,mul_comm]
  next h => simp [profile,h]

theorem heat_projection (hr : 0 < r) (ht : 0 < t) (ψ : CompactTest Space2) :
    (heatInput hr (window Space2 ψ.level) ht).project (realTest (-r) ψ.val) =
      (ψ.probe ht).data.o.asTest := by
  apply test_ext
  intro z
  rw [Input.project_val, (ψ.probe ht).kernel]
  change (test (-r) ψ.val (heatObs hr _ t z)).re = _
  rw [test_heatObs]
  exact profile_project _ ht z ψ (ψ.times_eq le_rfl)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem local_heat_white (hr : 0 < r) (ht : 0 < t) {ν : Measure (Local Space2 (-r))}
    [IsFiniteMeasure ν]
    (h : FamilyLaw (fun j => heatInput hr (window Space2 j) ht) (ν.map Subtype.val))
    {ι : Type*} [Fintype ι] (ψ : ι → CompactTest Space2)
    {ξ : LevyIntegration.Noise 2 P} (W : ξ.Isonormal) :
    ν.map (Joint.vector fun i => (ψ i).realPair (-r)) =
      P.map (Joint.vector fun i => Transport.ew W ((ψ i).probe ht)) := by
  have he := local_white_projection h ψ W (fun i => by
    rw [heat_projection]
    exact Transport.future_flat _)
  simpa only [heat_projection,Transport.ew] using he

theorem local_heat_integral (hr : 0 < r) (ht : 0 < t) [IsProbabilityMeasure P]
    {α : ℝ} {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    {X : Ω → Local Space2 (-r)}
    (hX : ∀ j, Hilbert.IsIntegral (heatInput hr (window Space2 j) ht) α N P
      (fun ω => (X ω).val j)) (ψ : CompactTest Space2) :
    NonlinearEW.IsIntegral (ψ.probe ht).data.o.asTest α N P (ψ.realPair (-r) ∘ X) := by
  have h := (hX ψ.level).project (realTest (-r) ψ.val) hN ha
  rw [heat_projection] at h
  exact h

variable {α : ℕ → ℝ} {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
  {P' : (n : ℕ) → Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
  {N : (n : ℕ) → Kernel (Ω' n) (Atom (Fin 2 → ℝ))} [∀ n, IsSFiniteKernel (N n)]

theorem local_heat_limit (hr : 0 < r) (ht : 0 < t)
    (hN : ∀ n, SatisfiesMecke (N n) (P' n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hα : Tendsto α atTop (𝓝 2)) :
    ∃ (X : (n : ℕ) → Ω' n → Local Space2 (-r)) (ν : ProbabilityMeasure (Local Space2 (-r))),
      (∀ j n, Hilbert.IsIntegral (heatInput hr (window Space2 j) ht) (α n)
        (N n) (P' n) (fun ω => (X n ω).val j)) ∧
      FamilyLaw (fun j => heatInput hr (window Space2 j) ht)
        ((ν : Measure (Local Space2 (-r))).map Subtype.val) ∧
      TendstoInDistribution X atTop id P' (ν : Measure (Local Space2 (-r))) :=
  exists_local_limit _ (heat_compatible hr ht) hN ha h₂ hα

/-- Full local convergence of the normalized linear convolution. -/
theorem local_heat_convergence (hr : 0 < r) (ht : 0 < t)
    (hN : ∀ n, SatisfiesMecke (N n) (P' n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hα : Tendsto α atTop (𝓝 2))
    {ι : Type*} [Fintype ι] {ξ : LevyIntegration.Noise 2 P} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω' n → Local Space2 (-r)) (ν : ProbabilityMeasure (Local Space2 (-r))),
      (∀ (ψ : CompactTest Space2) n, NonlinearEW.IsIntegral (ψ.probe ht).data.o.asTest (α n)
        (N n) (P' n) (ψ.realPair (-r) ∘ X n)) ∧
      (∀ ψ : ι → CompactTest Space2,
        (ν : Measure (Local Space2 (-r))).map (Joint.vector fun i => (ψ i).realPair (-r)) =
        P.map (Joint.vector fun i => Transport.ew W ((ψ i).probe ht))) ∧
      TendstoInDistribution X atTop id P' (ν : Measure (Local Space2 (-r))) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := local_heat_limit hr ht hN ha h₂ hα
  exact ⟨X,ν,fun ψ n => local_heat_integral hr ht (hN n) (ha n) (fun j => hX j n) ψ,
    fun ψ => local_heat_white hr ht hν ψ W,hlim⟩

end Planar
end NonlinearEW.Sobolev
