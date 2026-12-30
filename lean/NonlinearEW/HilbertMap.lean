import NonlinearEW.HilbertIntegral

/-!
# Continuous linear maps of the Hilbert integral

The compatibility with the pre-existing real integral is proved at each mark
cut-off, including for tests of either sign. This permits arbitrary linear
projections without constructing the Hilbert variable from its marginals.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α l b : ℝ}

def Input.map (F : Input d H) (L : H →L[ℝ] K) : Input d K where
  val q := L (F.val q)
  meas := L.continuous.measurable.comp F.meas
  int := L.integrable_comp F.int
  sq := by
    have hm : Measurable (fun q => ‖L (F.val q)‖^2) :=
      (L.continuous.measurable.comp F.meas).norm.pow_const _
    refine (F.sq.const_mul (‖L‖^2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _

omit [CompleteSpace H] [SecondCountableTopology H] [CompleteSpace K] [SecondCountableTopology K] in
@[simp] lemma Input.map_val (F : Input d H) (L : H →L[ℝ] K) (q : SpaceTime d) :
    (F.map L).val q = L (F.val q) := rfl

def Input.toTest (F : Input d ℝ) : Test d where
  val := F.val
  meas := F.meas
  int := F.int
  sq := by simpa only [Real.norm_eq_abs, sq_abs] using F.sq

def Input.project (F : Input d H) (L : H →L[ℝ] ℝ) : Test d :=
  (F.map L).toTest

omit [CompleteSpace H] [SecondCountableTopology H] in
@[simp] lemma Input.project_val (F : Input d H) (L : H →L[ℝ] ℝ) (q : SpaceTime d) :
    (F.project L).val q = L (F.val q) := rfl

omit [IsSFiniteKernel N] [SecondCountableTopology K] in
lemma Input.map_cut (F : Input d H) (L : H →L[ℝ] K) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hl : 0 < l) :
    (F.map L).cut α N l =ᵐ[P] fun ω => L (F.cut α N l ω) := by
  have hi := F.marked_above_int ha hl
  have he (z) : (F.map L).marked α (Ioi l) z = L (F.marked α (Ioi l) z) := by
    simp only [Input.marked, map_val, map_smul]
  filter_upwards [sample_integrable hN (F.marked_meas α measurableSet_Ioi) hi] with ω hw
  simp only [cut, centered, he, L.integral_comp_comm hw, L.integral_comp_comm hi, map_sub]

omit [IsSFiniteKernel N] [SecondCountableTopology K] in
theorem IsIntegral.map {F : Input d H} {X : Ω → H} (hX : IsIntegral F α N P X)
    (L : H →L[ℝ] K) (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) :
    IsIntegral (F.map L) α N P (fun ω => L (X ω)) := by
  refine ⟨L.continuous.measurable.comp hX.meas,L.integrable_comp hX.int,?_⟩
  have ht := hX.approx.const_mul ‖L‖
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [← integral_const_mul]
  have hi := F.cut_int hN ha hl
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hi.sub hX.int).norm.const_mul _) ?_
  filter_upwards [F.map_cut L hN ha hl] with ω hw
  simp only [hw, ← map_sub]
  exact L.le_opNorm _

lemma Input.real_cut (F : Input d ℝ) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hl : 0 < l) :
    signedCut F.toTest α N l =ᵐ[P] F.cut α N l := by
  have he : Joint.mark F.toTest α l = F.marked α (Ioi l) := by
    funext z
    simp only [Joint.mark, markAmplitude, toTest, marked, smul_eq_mul]
    ring
  filter_upwards [(Joint.one_cut F.toTest hN ha hl).2] with ω hw
  rw [hw.2, he]
  rfl

theorem IsIntegral.real {F : Input d ℝ} {X : Ω → ℝ} (hX : IsIntegral F α N P X)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) :
    NonlinearEW.IsIntegral F.toTest α N P X := by
  refine ⟨hX.meas,hX.int,(hX.eLpNorm_approx hN ha).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with l hl
  exact eLpNorm_congr_ae ((F.real_cut hN ha hl).symm.sub (EventuallyEq.refl _ _))

theorem IsIntegral.project {F : Input d H} {X : Ω → H} (hX : IsIntegral F α N P X)
    (L : H →L[ℝ] ℝ) (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) :
    NonlinearEW.IsIntegral (F.project L) α N P (fun ω => L (X ω)) :=
  (hX.map L hN ha).real hN ha

end NonlinearEW.Hilbert
