import NonlinearEW.HilbertWhite
import NonlinearEW.HilbertParseval

/-!
# The Hilbert-valued white-noise integral on a specified Gaussian space
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  {ξ : LevyIntegration.Noise d P'} {W : ξ.Isonormal}
  {F : Input d H} {Y Z : Ω' → H}

def Input.Future (F : Input d H) : Prop := ∀ q, q.1 ≤ 0 → F.val q = 0

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma Input.Future.project (hF : F.Future) (L : H →L[ℝ] ℝ) :
    Transport.future (F.project L) := by
  intro q hq
  rw [Input.project_val,hF q hq,map_zero]

/-- A measurable version on the given isonormal space, characterized by
all its scalar linear projections, without any finite-rank assumption. -/
structure IsWhiteIntegral (F : Input d H) (W : ξ.Isonormal) (Y : Ω' → H) : Prop where
  meas : Measurable Y
  project : ∀ L : H →L[ℝ] ℝ, (fun ω => L (Y ω)) =ᵐ[P'] Transport.white W (F.project L)

lemma IsWhiteIntegral.unique (hY : IsWhiteIntegral F W Y) (hZ : IsWhiteIntegral F W Z) :
    Y =ᵐ[P'] Z := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ H
  let := countable_basis b
  filter_upwards [ae_all_iff.mpr (fun i => (hY.project (innerSL ℝ (b i))).trans
    (hZ.project (innerSL ℝ (b i))).symm)] with ω hω
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply]
  exact hω i

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma IsWhiteIntegral.law (hY : IsWhiteIntegral F W Y) (hF : F.Future) :
    WhiteLaw F (P'.map Y) := by
  intro L
  rw [Measure.map_map L.continuous.measurable hY.meas]
  exact (Measure.map_congr (hY.project L)).trans (Transport.white_law W (hF.project L))

lemma white_second (W : ξ.Isonormal) {B : Test d} (hB : Transport.future B) :
    (∫⁻ ω, ‖Transport.white W B ω‖ₑ^2 ∂P') = ∫⁻ q, ‖B.val q‖ₑ^2 := by
  have ht := W.eval_sq (Transport.test_l2 B)
  rw [W.eval_eq (Transport.test_l2 B)] at ht
  have hi : Integrable (fun ω => Transport.white W B ω ^ 2) P' :=
    (Lp.memLp (W.W (Transport.l2 B))).integrable_sq
  have hv : (∫ y, Transport.test B y ^ 2 ∂LevyIntegration.base d) = ∫ q, B.val q ^ 2 := by
    rw [←(Transport.preserving d).integral_comp (Transport.coordinates d).measurableEmbedding]
    simp only [Transport.test,MeasurableEquiv.symm_apply_apply]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hB y (le_of_not_gt fun hp => hy ⟨hp,mem_univ _⟩),sq,zero_mul]
  have he : (∫ ω, Transport.white W B ω ^ 2 ∂P') = ∫ q, B.val q ^ 2 := ht.trans hv
  simp only [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal B.sq (ae_of_all _ fun _ => sq_nonneg _),he]

lemma IsWhiteIntegral.second (hY : IsWhiteIntegral F W Y) (hF : F.Future) :
    (∫⁻ ω, ‖Y ω‖ₑ^2 ∂P') = ∫⁻ q, ‖F.val q‖ₑ^2 := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ H
  rw [integral_parseval b hY.meas,integral_parseval b F.meas]
  apply tsum_congr
  intro i
  let L : H →L[ℝ] ℝ := innerSL ℝ (b i)
  have hs := white_second W (hF.project L)
  simp only [Input.project_val] at hs
  change (∫⁻ ω, ‖L (Y ω)‖ₑ^2 ∂P') = ∫⁻ q, ‖L (F.val q)‖ₑ^2
  rw [←hs]
  apply lintegral_congr_ae
  filter_upwards [hY.project L] with ω hω
  rw [hω]

lemma IsWhiteIntegral.memLp (hY : IsWhiteIntegral F W Y) (hF : F.Future) : MemLp Y 2 P' := by
  rw [memLp_two_iff_integrable_sq_norm hY.meas.aestronglyMeasurable]
  refine ⟨(hY.meas.norm.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,hY.second hF]
  simp only [←ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal F.sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

theorem IsWhiteIntegral.isometry (hY : IsWhiteIntegral F W Y) (hF : F.Future) :
    (∫ ω, ‖Y ω‖^2 ∂P') = ∫ q, ‖F.val q‖^2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hY.meas.aestronglyMeasurable).mp (hY.memLp hF)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hi.aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => sq_nonneg _) F.sq.aestronglyMeasurable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,hY.second hF]

end NonlinearEW.Hilbert
