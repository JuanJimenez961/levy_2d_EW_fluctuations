import NonlinearEW.HilbertGaussian
import NonlinearEW.StrongSpaceReconstruct

/-!
# Joint Hilbert central limit theorem with a prescribed isonormal realization
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {d : ℕ} {ι : Type*} [Countable ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ξ : LevyIntegration.Noise d P'}

omit [IsProbabilityMeasure P'] in
/-- All scalar projections can be realized simultaneously on the
given space, also for a countable family of varying Hilbert spaces. -/
theorem FamilyLaw.realize {F : ∀ i, Input d (E i)} {μ : Measure (∀ i, E i)}
    [IsProbabilityMeasure μ] (hμ : FamilyLaw F μ) (hF : ∀ i, (F i).Future)
    (W : ξ.Isonormal) :
    ∃ Y : Ω' → ∀ i, E i, Measurable Y ∧ P'.map Y = μ ∧
      ∀ i, IsWhiteIntegral (F i) W (fun ω => Y ω i) := by
  let C := Σ i, E i →L[ℝ] ℝ
  let f (c : C) (x : ∀ i, E i) := c.2 (x c.1)
  let Z (c : C) := Transport.white W ((F c.1).project c.2)
  have hc (c : C) : Continuous (f c) := c.2.continuous.comp (continuous_apply c.1)
  have hs (x y : ∀ i, E i) (hx : ∀ c, f c x = f c y) : x = y := by
    funext i
    exact ext_inner_left ℝ fun v => hx ⟨i,innerSL ℝ v⟩
  obtain ⟨Y,hm,he,hY⟩ := StrongSpace.realize (ν:=μ) (P':=P') f hc hs Z
    (fun _ => Transport.white_meas W _)
    (fun {_} _ c => hμ.white_projection (fun j => (c j).1) (fun j => (c j).2)
      W (fun _ => (hF _).project _))
  exact ⟨Y,hm,he,fun i => ⟨(measurable_pi_apply i).comp hm,fun L => hY ⟨i,L⟩⟩⟩

variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
  (h : Tendsto α atTop (𝓝 2))

include hN ha hb h

/-- The joint Gaussian limit for arbitrary L¹ ∩ L² Hilbert kernels
supported in positive times, on any prescribed white-noise space. -/
theorem countable_driven (F : ∀ i, Input d (E i)) (hF : ∀ i, (F i).Future)
    (W : ξ.Isonormal) :
    ∃ (X : ∀ i, (n : ℕ) → Ω n → E i) (Y : Ω' → ∀ i, E i),
      (∀ i n, IsIntegral (F i) (α n) (N n) (P n) (X i n)) ∧ Measurable Y ∧
      (∀ i, IsWhiteIntegral (F i) W (fun ω => Y ω i)) ∧
      TendstoInDistribution (fun n ω i => X i n ω) atTop Y P P' := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := exists_countable_limit F hN ha hb h
  obtain ⟨Y,hm,he,hY⟩ := hν.realize hF W
  exact ⟨X,Y,hX,hm,hY,StrongSpace.weak_of_law hlim hm he⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem driven (F : Input d H) (hF : F.Future) (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → H) (Y : Ω' → H),
      (∀ n, IsIntegral F (α n) (N n) (P n) (X n)) ∧ IsWhiteIntegral F W Y ∧
      TendstoInDistribution X atTop Y P P' := by
  obtain ⟨X,Y,hX,_,hY,hlim⟩ := countable_driven hN ha hb h (E:=fun _ : Unit => H)
    (fun _ => F) (fun _ => hF) W
  exact ⟨X (),_,hX (),hY (),hlim.continuous_comp (continuous_apply ())⟩

end NonlinearEW.Hilbert
