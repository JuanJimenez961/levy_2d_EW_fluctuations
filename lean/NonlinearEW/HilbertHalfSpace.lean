import NonlinearEW.HilbertDriven
import NonlinearEW.HilbertRepresentative

/-!
# The noise central limit theorem for L¹ ∩ L² kernels on positive times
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [IsProbabilityMeasure P'] in
lemma IsWhiteIntegral.norm_sq {F : Input d H} {f : SpaceTime d → H} {W : ξ.Isonormal}
    {Y : Ω' → H} (hY : IsWhiteIntegral F W Y) (hF : F.Future)
    (he : F.val =ᵐ[volume.restrict (Transport.times d)] f) :
    (∫ ω, ‖Y ω‖^2 ∂P') = ∫ z in Transport.times d, ‖f z‖^2 := by
  rw [hY.isometry hF]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=Transport.times d) (f:=fun q => ‖F.val q‖^2) ?_).symm ?_
  · intro q hq
    rw [hF q (le_of_not_gt fun h => hq ⟨h,mem_univ _⟩),norm_zero,sq,zero_mul]
  · apply integral_congr_ae
    filter_upwards [he] with q hq
    rw [hq]

variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
  (h : Tendsto α atTop (𝓝 2))

include hN ha hb h

/-- Normalized compensated integrals of a countable family of L¹ ∩ L²
functions converge jointly in the product of the Hilbert norm topologies.
Each limiting integral is realized on the specified isonormal space, and
its exact second moment is the squared L² norm of the original function. -/
theorem half_space_limit (f : ∀ i, SpaceTime d → E i)
    (hi : ∀ i, IntegrableOn (f i) (Transport.times d))
    (hs : ∀ i, MemLp (f i) 2 (volume.restrict (Transport.times d))) (W : ξ.Isonormal) :
    ∃ (F : ∀ i, Input d (E i)) (X : ∀ i, (n : ℕ) → Ω n → E i) (Y : Ω' → ∀ i, E i),
      (∀ i, (F i).Future ∧ (F i).val =ᵐ[volume.restrict (Transport.times d)] f i) ∧
      (∀ i n, IsIntegral (F i) (α n) (N n) (P n) (X i n)) ∧ Measurable Y ∧
      (∀ i, IsWhiteIntegral (F i) W (fun ω => Y ω i)) ∧
      (∀ i, (∫ ω, ‖Y ω i‖^2 ∂P') = ∫ q in Transport.times d, ‖f i q‖^2) ∧
      TendstoInDistribution (fun n ω i => X i n ω) atTop Y P P' := by
  choose F hF he using fun i => exists_input (hi i) (hs i)
  obtain ⟨X,Y,hX,hm,hY,hlim⟩ := countable_driven hN ha hb h F hF W
  exact ⟨F,X,Y,fun i => ⟨hF i,he i⟩,hX,hm,hY,fun i => (hY i).norm_sq (hF i) (he i),hlim⟩

/-- The single-function form in the original Hilbert norm topology. -/
theorem half_space_single (f : SpaceTime d → H)
    (hi : IntegrableOn f (Transport.times d))
    (hs : MemLp f 2 (volume.restrict (Transport.times d))) (W : ξ.Isonormal) :
    ∃ (F : Input d H) (X : (n : ℕ) → Ω n → H) (Y : Ω' → H),
      F.Future ∧ F.val =ᵐ[volume.restrict (Transport.times d)] f ∧
      (∀ n, IsIntegral F (α n) (N n) (P n) (X n)) ∧ IsWhiteIntegral F W Y ∧
      (∫ ω, ‖Y ω‖^2 ∂P') = (∫ q in Transport.times d, ‖f q‖^2) ∧
      TendstoInDistribution X atTop Y P P' := by
  obtain ⟨F,hF,he⟩ := exists_input hi hs
  obtain ⟨X,Y,hX,hY,hlim⟩ := driven hN ha hb h F hF W
  exact ⟨F,X,Y,hF,he,hX,hY,hY.norm_sq hF he,hlim⟩

end NonlinearEW.Hilbert
