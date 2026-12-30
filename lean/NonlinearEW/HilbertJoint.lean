import NonlinearEW.HilbertLimit

/-!
# Joint limits for finite products of Hilbert spaces

The spaces of the coordinates may differ. For example one can keep a
distribution-valued observation and real probes of the same noise together.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α l b : ℝ}

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] [IsProbabilityMeasure P]
  [IsSFiniteKernel N] in
lemma IsIntegral.congr {F : Input d H} {X Y : Ω → H} (h : IsIntegral F α N P X)
    (hm : Measurable Y) (he : X =ᵐ[P] Y) : IsIntegral F α N P Y := by
  refine ⟨hm,h.int.congr he,h.approx.congr fun l => integral_congr_ae ?_⟩
  filter_upwards [he] with ω hw
  rw [hw]

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

section Finite

variable [Fintype ι]

/-- Finite Hilbert direct sum of the inputs. -/
def Input.pi (F : ∀ i, Input d (E i)) : Input d (PiLp 2 E) where
  val q := WithLp.toLp 2 (fun i => (F i).val q)
  meas := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval (f := fun q i => (F i).val q) (fun i => (F i).meas))
  int := integrable_piLp_iff.mpr (fun i => (F i).int)
  sq := by
    simp_rw [PiLp.norm_sq_eq_of_L2]
    exact integrable_finsetSum _ fun i _ => (F i).sq

omit [∀ i, CompleteSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] in
@[simp] theorem Input.pi_val (F : ∀ i, Input d (E i)) (q : SpaceTime d) (i : ι) :
    (Input.pi F).val q i = (F i).val q := rfl

omit [IsSFiniteKernel N] in
theorem IsIntegral.pi (F : ∀ i, Input d (E i))
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    {Y : Ω → PiLp 2 E} (hY : IsIntegral (Input.pi F) α N P Y) (i : ι) :
    IsIntegral (F i) α N P (fun ω => Y ω i) := by
  have he : (Input.pi F).map (PiLp.proj 2 E i) = F i := rfl
  have h := hY.map (PiLp.proj 2 E i) hN ha
  rwa [he] at h

theorem pi_integral (F : ∀ i, Input d (E i))
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (h₂ : α < 2)
    {Y : ∀ i, Ω → E i} (hY : ∀ i, IsIntegral (F i) α N P (Y i)) :
    IsIntegral (Input.pi F) α N P (fun ω => WithLp.toLp 2 (fun i => Y i ω)) := by
  obtain ⟨Z,hZ⟩ := exists_integral (Input.pi F) hN ha h₂
  refine hZ.congr ((WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval (f := fun ω i => Y i ω) (fun i => (hY i).meas))) ?_
  filter_upwards [ae_all_iff.mpr fun i => (hZ.pi F hN ha i).ae_unique (hY i) hN ha] with ω hw
  exact PiLp.ext hw

section Rows

variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
  {X : ∀ i, (n : ℕ) → Ω n → E i}

/-- The finite-family clause of the noise central limit theorem. -/
theorem joint_limit (F : ∀ i, Input d (E i))
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    (hX : ∀ i n, IsIntegral (F i) (α n) (N n) (P n) (X i n)) :
    ∃ ν : ProbabilityMeasure (PiLp 2 E), WhiteLaw (Input.pi F) (ν : Measure (PiLp 2 E)) ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => X i n ω))
        atTop id P (ν : Measure (PiLp 2 E)) :=
  gaussian_limit (Input.pi F) hN ha h₂ ht
    (fun n => pi_integral F (hN n) (ha n) (h₂ n) (fun i => hX i n))

end Rows
end Finite
end NonlinearEW.Hilbert
