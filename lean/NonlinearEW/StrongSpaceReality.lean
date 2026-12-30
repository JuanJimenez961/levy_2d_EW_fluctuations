import NonlinearEW.StrongSpaceCutoffWhite

/-!
# Real distributions and extension by zero outside positive times
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
open NonlinearEW.Hilbert
variable {q : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : LevyIntegration.Noise 2 P} {W : ξ.Isonormal}
  {g₀ : ℝ} {ht : ∀ i, 0 < T i}

section Tests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : DistributionOn E}

/-- The complex-linear test convention is real on every real-valued
smooth test, with the condition imposed on the entire distribution. -/
def RealAction (u : DistributionOn E) : Prop :=
  ∀ ψ : SmoothTests E, (∀ x, (ψ x).im = 0) → (u ψ).im = 0

def PositiveSupport (u : DistributionOn Space3) : Prop :=
  ∀ ψ : SmoothTests Space3, (∀ x, 0 < x 0 → ψ x = 0) → u ψ = 0

lemma real_of_zero_re (hu : ∀ ψ : SmoothTests E, (∀ x, (ψ x).re = 0) → (u ψ).re = 0) :
    RealAction u := by
  intro ψ hψ
  have h := hu (Complex.I • ψ) fun x => by
    change (Complex.I * ψ x).re = 0
    rw [Complex.I_mul_re,hψ,neg_zero]
  simpa only [map_smul,smul_eq_mul,Complex.I_mul_re,neg_eq_zero] using h

lemma real_and_supported {u : DistributionOn Space3}
    (hu : ∀ ψ : SmoothTests Space3, (∀ x, 0 < x 0 → (ψ x).re = 0) → (u ψ).re = 0) :
    RealAction u ∧ PositiveSupport u := by
  refine ⟨real_of_zero_re (fun ψ h => hu ψ fun x _ => h x),fun ψ hψ => ?_⟩
  apply Complex.ext
  · exact hu ψ fun x hx => by rw [hψ x hx,Complex.zero_re]
  · have h := hu (Complex.I • ψ) fun x hx => by
      change (Complex.I * ψ x).re = 0
      rw [hψ x hx,mul_zero,Complex.zero_re]
    simpa only [map_smul,smul_eq_mul,Complex.I_mul_re,neg_eq_zero,Complex.zero_im] using h

open TopologicalSpace

/-- Restriction to real-valued test functions in Mathlib's real
distribution space. -/
def realAction (u : DistributionOn E) : 𝓓'((⊤ : Opens E),ℝ) :=
  Complex.reCLM.comp ((u.restrictScalars ℝ).comp (TestFunction.postcompCLM Complex.ofRealCLM))

lemma RealAction.realAction_eq (hu : RealAction u) (ψ : 𝓓((⊤ : Opens E),ℝ)) :
    (realAction u ψ : ℂ) = u (TestFunction.postcompCLM Complex.ofRealCLM ψ) := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im,hu _ (fun _ => rfl)]

end Tests

lemma white_zero {B : Test 2} (W : ξ.Isonormal) (h : ∀ z, B.val z = 0) :
    Transport.white W B =ᵐ[P] 0 := by
  have hl : Transport.l2 B = 0 := by
    apply Lp.ext
    filter_upwards [(Transport.test_l2 B).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (LevyIntegration.base 2)] with y hy hz
    exact hy.trans ((h _).trans hz.symm)
  unfold Transport.white
  rw [hl,map_zero]
  exact Lp.coeFn_zero ℝ 2 P

lemma stable_zero {B : Test 2} {N : Kernel Ω Profile.Z} {α : ℝ} {X : Ω → ℝ}
    (h : ∀ z, B.val z = 0) (hX : NonlinearEW.IsIntegral B α N P X) : X =ᵐ[P] 0 := by
  have he : B.opposite = B := test_ext fun z => by
    change - B.val z = B.val z
    rw [h,neg_zero]
  apply hX.ae_unique
  refine ⟨measurable_zero,integrable_zero _ _ _,?_⟩
  simp [signedCut,he]

lemma white_zero_test {ψ : SmoothTests Space3} (hψ : ∀ x, 0 < x 0 → (ψ x).re = 0)
    (z : SpaceTime 2) : (noiseTest (compact ψ)).val z = 0 := by
  rw [noiseTest_val]
  split
  next hz => exact hψ _ (by simpa only [spaceTime_time] using hz)
  · rfl

lemma simultaneous_noise (hq : 3/2 < q) {Y : Ω → NoiseState q} (hm : Measurable Y)
    (h : ∀ ψ : SmoothTests Space3, (∀ x, 0 < x 0 → (ψ x).re = 0) →
      (noiseRead (compact ψ) ∘ Y) =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, RealAction (Y ω).action ∧ PositiveSupport (Y ω).action := by
  let := noise_polish hq
  let A := {ψ : SmoothTests Space3 // ∀ x, 0 < x 0 → (ψ x).re = 0}
  have hh := ae_all_closed (μ:=P) hm
    (Q:=fun ψ : A => fun x => noiseRead (compact ψ.val) x = 0)
    (fun _ => isClosed_eq (noiseRead_continuous hq _) continuous_const)
    (fun ψ => h ψ.val ψ.property)
  exact hh.mono (fun _ hω => real_and_supported fun ψ hψ => hω ⟨ψ,hψ⟩)

theorem noise_real (hq : 3/2 < q) {Y : Ω → NoiseState q} (hm : Measurable Y)
    (hY : ∀ ψ, noiseRead ψ ∘ Y =ᵐ[P] Transport.white W (noiseTest ψ)) :
    ∀ᵐ ω ∂P, RealAction (Y ω).action ∧ PositiveSupport (Y ω).action :=
  simultaneous_noise hq hm fun ψ hψ => (hY (compact ψ)).trans (white_zero W (white_zero_test hψ))

theorem NoiseSample.real {α : ℝ} {N : Kernel Ω Profile.Z} {hq : 3/2 < q}
    {X : Ω → NoiseState q} (hX : NoiseSample N P α hq X) :
    ∀ᵐ ω ∂P, RealAction (X ω).action ∧ PositiveSupport (X ω).action :=
  simultaneous_noise hq hX.meas fun ψ hψ => stable_zero (white_zero_test hψ) (hX.tested (compact ψ))

lemma zero_probe {t : ℝ} (ht : 0 < t) {ψ : SmoothTests Space2} (hψ : ∀ x, (ψ x).re = 0)
    (z : SpaceTime 2) : ((compact ψ).probe ht).data.o.asTest.val z = 0 := by
  rw [Flat.Probe.kernel]
  change (if z.1 ∈ Ioo 0 t then evolve (fun x => (ψ (toPlane x)).re) (t-z.1) z.2 else 0) = 0
  simp [evolve,hψ]

theorem spatial_real [Countable ι] [Countable κ] (hr : 0 < r)
    {Y : Ω → DistributionState ι κ r} (hm : Measurable Y)
    (hY : ∀ c, evaluate c ∘ Y =ᵐ[P] ew W g₀ (probe ht D c)) :
    ∀ᵐ ω ∂P, ∀ i, RealAction ((Y ω).1 i).action := by
  let := distribution_polish (ι:=ι) (κ:=κ) hr.le
  let A := {ψ : SmoothTests Space2 // ∀ x, (ψ x).re = 0}
  apply ae_all_iff.mpr
  intro i
  have hh (ψ : A) : ∀ᵐ ω ∂P, evaluate (.inl (i,compact ψ.val)) (Y ω) = 0 := by
    filter_upwards [hY (.inl (i,compact ψ.val)),
      white_zero W (zero_probe (ht i) ψ.property)] with ω hω hz
    change evaluate _ (Y ω) = amplitude g₀ *
      Transport.white W ((compact ψ.val).probe (ht i)).data.o.asTest ω at hω
    rw [hω,hz,Pi.zero_apply,mul_zero]
  have he := ae_all_closed (μ:=P) hm
    (Q:=fun ψ : A => fun x => evaluate (.inl (i,compact ψ.val)) x = 0)
    (fun _ => isClosed_eq (continuous_evaluate hr.le _) continuous_const) hh
  exact he.mono (fun _ hω => real_of_zero_re fun ψ hψ => hω ⟨ψ,hψ⟩)

theorem joint_real [Countable ι] [Countable κ] (hq : 3/2 < q) (hr : 0 < r)
    {Y : Ω → JointState ι κ q r} (hm : Measurable Y)
    (hY : ∀ c, jointRead c ∘ Y =ᵐ[P] Transport.white W (Combined.kernel ht D c)) :
    ∀ᵐ ω ∂P, RealAction (Y ω).1.action ∧ PositiveSupport (Y ω).1.action ∧
      ∀ i, RealAction ((Y ω).2.1 i).action := by
  filter_upwards [noise_real hq (continuous_fst.measurable.comp hm) (noise_of_joint hY),
    spatial_real hr (continuous_snd.measurable.comp hm) (spatial_of_joint hY)] with ω ha hb
  exact ⟨ha.1,ha.2,hb⟩

theorem DistributionSample.real {α β : ℝ} {N : Kernel Ω Profile.Z}
    {X : Ω → DistributionState ι κ r} (hX : DistributionSample N P α β ht D X) :
    ∀ᵐ ω ∂P, ∀ i, RealAction ((X ω).1 i).action := by
  filter_upwards [hX.fields] with ω hω
  intro i
  apply real_of_zero_re
  intro ψ hψ
  let φ := window Space2 (compact ψ).level
  have he : φ.times (compact ψ).val = (compact ψ).val := (compact ψ).times_eq le_rfl
  have hw : productTest φ (compact ψ).val = ψ := by
    apply TestFunction.ext
    intro x
    change φ.times (compact ψ).val x = _
    rw [he]
    rfl
  rw [←hw,←LocalDistribution.evaluate]
  change realTest (-r) (compact ψ).val (((X ω).1 i).sectionAt φ) = 0
  rw [eval_spatial (hω i φ)]
  have hz (x : Space 2) : spatialTest φ (compact ψ).val x = 0 := by
    rw [spatialTest,he]
    exact hψ _
  simp only [hz,zero_mul,integral_zero]

theorem JointSample.real {α β : ℝ} {N : Kernel Ω Profile.Z} {hq : 3/2 < q}
    {X : Ω → JointState ι κ q r} (hX : JointSample N P α β hq ht D X) :
    ∀ᵐ ω ∂P, RealAction (X ω).1.action ∧ PositiveSupport (X ω).1.action ∧
      ∀ i, RealAction ((X ω).2.1 i).action := by
  filter_upwards [hX.noise.real,hX.solution.real] with ω ha hb
  exact ⟨ha.1,ha.2,hb⟩

end NonlinearEW.StrongSpace
