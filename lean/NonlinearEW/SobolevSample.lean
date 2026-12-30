import NonlinearEW.SobolevProduct

/-!
# Simultaneous samples on the given Poisson noise

The bounded measurable probes are separate observations. They do not
require the Sobolev topology to act on nonsmooth tests.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Combined
open NonlinearEW.White NonlinearEW.Hilbert NonlinearEW.Sobolev.Planar

variable {ι κ : Type*} {q r : ℝ}
  {T : ι → ℝ} {D : κ → Flat.Probe}

structure Sample {Ω : Type*} [MeasurableSpace Ω]
    (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β : ℝ)
    (hq : 3/2 < q) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (X : Ω → State ι κ q r) : Prop where
  meas : Measurable X
  noise : ∀ j, Hilbert.IsIntegral (noiseInput hq (window Space3 j)) α N P
    (fun ω => (X ω).1.val j)
  field : ∀ i, LocalVersion P (mild N α β (ht i)) (fun ω => (X ω).2.1 i)
  probe : ∀ k, (fun ω => (X ω).2.2 k) =ᵐ[P] Flat.mildObservation (D k) N α β

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Profile.Z)} [∀ n, IsSFiniteKernel (N n)]

  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
include hN ha h₂ hβ h hg

lemma probe_compared (D : Flat.Probe) {X : (n : ℕ) → Ω n → ℝ}
    (hX : ∀ n, X n =ᵐ[P n] Flat.mildObservation D (N n) (α n) (β n)) :
    Compared (scalar D.data.o.asTest) α N P X := by
  intro Y hY
  have he := D.data.affine_comparison D.affine hN ha h₂ hβ h hg (X:=Y)
    (fun n => (hY n).real (hN n) (ha n))
  have ht := ENNReal.tendsto_ofReal he
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr fun n => ?_
  have h₁ := (hX n).trans (Flat.tested_mild_eq D (hN n) (ha n) (hβ n).le).symm
  rw [← D.normalization] at h₁
  have hi := (D.data.normalized_int (hN n) (ha n) (h₂ n) (hβ n).le).sub (hY n).int
  rw [eLpNorm_congr_ae (h₁.sub (EventuallyEq.refl _ (Y n))),
    eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp only [Pi.sub_apply,Real.norm_eq_abs]

theorem sample_exists (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ X : (n : ℕ) → Ω n → State ι κ q r,
      ∀ n, Sample (N n) (P n) (α n) (β n) hq ht D (X n) := by
  obtain ⟨A,_,hA,_,_⟩ := local_noise_limit hq hN ha h₂ h
  have hA' (n) : Measurable (A n) := by
    have hm : Measurable (fun ω => (A n ω).val) := Measurable.of_eval fun j => (hA j n).meas
    exact hm.subtype_mk (h:=fun ω => (A n ω).property)
  have hex (i) : ∃ X : (n : ℕ) → Ω n → Local Space2 (-r),
      ∀ n, LocalVersion (P n) (mild (N n) (α n) (β n) (ht i)) (X n) := by
    obtain ⟨B,_,hB,_,_⟩ := local_mild_limit hN ha h₂ hβ h hg hr (ht i)
    exact ⟨B,hB⟩
  choose B hB using hex
  let X (n) (ω : Ω n) := (A n ω,fun i => B i n ω,fun k =>
    (D k).data.normalized (N n) (α n) (β n) ω)
  refine ⟨X,fun n => ⟨?_,fun j => hA j n,fun i => hB i n,fun k => ?_⟩⟩
  · exact (hA' n).prodMk ((Measurable.of_eval (fun i => (hB i n).meas)).prodMk
      (Measurable.of_eval fun k => (D k).data.normalized_meas))
  · change (D k).data.normalized _ _ _ =ᵐ[_] _
    rw [(D k).normalization]
    exact Flat.tested_mild_eq _ (hN n) (ha n) (hβ n).le

lemma sample_compared (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    {X : (n : ℕ) → Ω n → State ι κ q r}
    (hX : ∀ n, Sample (N n) (P n) (α n) (β n) hq ht D (X n)) (i : Index ι κ) :
    Compared (kernels hq hr ht D i) α N P (fun n ω => unpack (X n ω) i) := by
  rcases i with j|⟨i,j⟩|k
  · exact compared_refl hN ha (fun n => (hX n).noise j)
  · exact mild_compared hN ha h₂ hβ h hg hr (ht i)
      (Eventually.of_forall fun n => ((hX n).field i).window j)
  · exact probe_compared hN ha h₂ hβ h hg (D k) (fun n => (hX n).probe k)

end Combined
end NonlinearEW.Sobolev
