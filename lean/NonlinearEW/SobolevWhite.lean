import NonlinearEW.SobolevNoise
import NonlinearEW.HilbertWhite

/-!
# Distributional evaluation and identification of the local Gaussian noise

A compactly supported Schwartz test is evaluated at any sufficiently large
localization. The evaluation stabilizes, is continuous, and the joint law
in the limit is that of the corresponding tests of the same white noise.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open NonlinearEW.Hilbert

structure CompactTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : 𝓢(E,ℂ)
  compact : HasCompactSupport val

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {d : ℕ} {s : ℝ} {ι : Type*} [Fintype ι]

namespace CompactTest

variable (ψ : CompactTest E)

omit [MeasurableSpace E] [BorelSpace E] in
lemma exists_level : ∃ n : ℕ, ∀ m ≥ n, ∀ x ∈ tsupport ψ.val, (window E m).val x = 1 :=
  eventually_atTop.mp (window_exhausts ψ.compact)

def level := ψ.exists_level.choose

omit [MeasurableSpace E] [BorelSpace E] in
lemma times_eq {j : ℕ} (hj : ψ.level ≤ j) : (window E j).times ψ.val = ψ.val := by
  ext x
  rw [Cutoff.times_apply]
  by_cases hx : ψ.val x = 0
  · rw [hx,smul_zero]
  rw [ψ.exists_level.choose_spec j hj x (subset_tsupport _ hx),one_smul]

def pairing (s : ℝ) (v : Local E s) : ℂ := test s ψ.val (v.val ψ.level)

lemma pairing_eq {j : ℕ} (hj : ψ.level ≤ j) (v : Local E s) :
    ψ.pairing s v = test s ψ.val (v.val j) := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [ih,(localSet_iff _).mp v.property j ψ.val,ψ.times_eq h]

def realPair (s : ℝ) (v : Local E s) : ℝ := (ψ.pairing s v).re

lemma realPair_eq {j : ℕ} (hj : ψ.level ≤ j) (v : Local E s) :
    ψ.realPair s v = realTest s ψ.val (v.val j) := by
  rw [realPair,ψ.pairing_eq hj]
  rfl

lemma continuous_pairing (s : ℝ) : Continuous (ψ.pairing s) :=
  (test s ψ.val).continuous.comp ((continuous_apply ψ.level).comp continuous_subtype_val)

lemma continuous_realPair (s : ℝ) : Continuous (ψ.realPair s) :=
  Complex.continuous_re.comp (ψ.continuous_pairing s)

end CompactTest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure (Local E s)} [IsFiniteMeasure μ]

theorem local_white_projection {F : ℕ → Input d H^{s}(E)}
    (h : FamilyLaw F (μ.map Subtype.val))
    (ψ : ι → CompactTest E) {ξ : LevyIntegration.Noise d P} (W : ξ.Isonormal)
    (hf : ∀ i, Transport.future ((F (ψ i).level).project (realTest s (ψ i).val))) :
    μ.map (Joint.vector fun i => (ψ i).realPair s) = P.map (Joint.vector fun i =>
      Transport.white W ((F (ψ i).level).project (realTest s (ψ i).val))) := by
  have he := h.white_projection (fun i => (ψ i).level) (fun i => realTest s (ψ i).val) W hf
  have hm (i) : Measurable (fun x : ℕ → H^{s}(E) => realTest s (ψ i).val (x (ψ i).level)) :=
    (realTest s (ψ i).val).continuous.measurable.comp (measurable_pi_apply _)
  rw [Measure.map_map (Joint.vector_meas hm) measurable_subtype_coe] at he
  exact he

variable {q : ℝ}

/-- Kernel of a positive-time test without any window in its formula. -/
def noiseTest (ψ : CompactTest Space3) : Test 2 :=
  (noiseInput (q:=2) (by norm_num) (window Space3 ψ.level)).project (realTest (-2) ψ.val)

@[simp] theorem noiseTest_val (ψ : CompactTest Space3) (z : SpaceTime 2) :
    (noiseTest ψ).val z = if 0 < z.1 then (ψ.val (spaceTimeEquiv z)).re else 0 := by
  rw [noiseTest,noise_projection]
  have he := congrArg (fun f : 𝓢(Space3,ℂ) => (f (spaceTimeEquiv z)).re) (ψ.times_eq le_rfl)
  simp only [Cutoff.times_apply,Complex.smul_re,smul_eq_mul] at he
  rw [he]

theorem noiseTest_eq (hq : 3/2 < q) (ψ : CompactTest Space3) :
    (noiseInput hq (window Space3 ψ.level)).project (realTest (-q) ψ.val) = noiseTest ψ := by
  have he : ∀ q' : ℝ, ∀ hq' : 3/2 < q',
      ((noiseInput hq' (window Space3 ψ.level)).project (realTest (-q') ψ.val)).val =
      (noiseTest ψ).val := by
    intro q' hq'
    funext z
    rw [noise_projection,noiseTest,noise_projection]
  exact (show ∀ a b : Test 2, a.val = b.val → a = b by
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ he
    cases he
    rfl) _ _ (he q hq)

theorem local_noise_white (hq : 3/2 < q) {ν : Measure (Local Space3 (-q))}
    [IsFiniteMeasure ν]
    (h : FamilyLaw (fun j => noiseInput hq (window Space3 j)) (ν.map Subtype.val))
    (ψ : ι → CompactTest Space3) {ξ : LevyIntegration.Noise 2 P} (W : ξ.Isonormal) :
    ν.map (Joint.vector fun i => (ψ i).realPair (-q)) =
      P.map (Joint.vector fun i => Transport.white W (noiseTest (ψ i))) := by
  have he := local_white_projection h ψ W (fun i z hz => by
    simp only [noise_projection,ite_eq_right (not_lt.mpr hz)])
  simpa only [noiseTest_eq hq] using he

theorem local_noise_integral (hq : 3/2 < q) [IsProbabilityMeasure P]
    {α : ℝ} {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    {X : Ω → Local Space3 (-q)}
    (hX : ∀ j, Hilbert.IsIntegral (noiseInput hq (window Space3 j)) α N P
      (fun ω => (X ω).val j)) (ψ : CompactTest Space3) :
    NonlinearEW.IsIntegral (noiseTest ψ) α N P (ψ.realPair (-q) ∘ X) := by
  have h := (hX ψ.level).project (realTest (-q) ψ.val) hN ha
  rw [noiseTest_eq hq] at h
  exact h

variable {α : ℕ → ℝ} {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
  {P' : (n : ℕ) → Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
  {N : (n : ℕ) → Kernel (Ω' n) (Atom (Fin 2 → ℝ))} [∀ n, IsSFiniteKernel (N n)]

/-- The tested rows are the original normalized compensated integrals.
The limit on all compact tests uses one common white noise. -/
theorem local_noise_convergence (hq : 3/2 < q)
    (hN : ∀ n, SatisfiesMecke (N n) (P' n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    {ξ : LevyIntegration.Noise 2 P} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω' n → Local Space3 (-q)) (ν : ProbabilityMeasure (Local Space3 (-q))),
      (∀ (ψ : CompactTest Space3) n, NonlinearEW.IsIntegral (noiseTest ψ) (α n)
        (N n) (P' n) (ψ.realPair (-q) ∘ X n)) ∧
      (∀ ψ : ι → CompactTest Space3,
        (ν : Measure (Local Space3 (-q))).map (Joint.vector fun i => (ψ i).realPair (-q)) =
        P.map (Joint.vector fun i => Transport.white W (noiseTest (ψ i)))) ∧
      TendstoInDistribution X atTop id P' (ν : Measure (Local Space3 (-q))) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := local_noise_limit hq hN ha h₂ ht
  exact ⟨X,ν,fun ψ n => local_noise_integral hq (hN n) (ha n) (fun j => hX j n) ψ,
    fun ψ => local_noise_white hq hν ψ W,hlim⟩

end NonlinearEW.Sobolev
