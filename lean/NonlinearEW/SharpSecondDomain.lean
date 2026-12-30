import NonlinearEW.SharpSecond

/-!
# First-moment domain for the add-one calculus
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

/-- The first moment suffices both for pathwise compensation and bounded duality. -/
structure First (N : Kernel Ω Z) (P : Measure Ω) (α : ℝ) (G : Z → Env → ℝ) : Prop where
  meas : Measurable (uncurry G)
  pred : IsPredictableFun G
  finite : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞

variable {G H : Z → Env → ℝ} {f : Z → ℝ}

namespace First

omit [IsSFiniteKernel N] in
theorem const (hf : Measurable f) (hi : Integrable f (intensity 2 α)) :
    First N P α fun z _ => f z := by
  refine ⟨hf.comp measurable_fst,fun _ _ _ _ => rfl,?_⟩
  rw [lintegral_const,measure_univ,mul_one]
  exact hi.hasFiniteIntegral.ne

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
theorem sub (hG : First N P α G) (hH : First N P α H) :
    First N P α fun z n => G z n - H z n := by
  refine ⟨hG.meas.sub hH.meas,fun z y n h => by rw [hG.pred z y n h,hH.pred z y n h],?_⟩
  have hm : Measurable fun u : Ω × Z => ‖G u.2 (N u.1)‖ₑ :=
    (measurable_comp_kernel hG.meas).eNorm.comp measurable_swap
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hG.finite,hH.finite⟩) ?_
  rw [← lintegral_add_left hm.lintegral_prod_right']
  apply lintegral_mono
  intro ω
  dsimp only
  have hmω : Measurable fun z => ‖G z (N ω)‖ₑ := hm.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hmω]
  exact lintegral_mono fun z => eNorm_sub_le

theorem ae_integrable (hG : First N P α G) (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, Integrable (fun z => G z (N ω)) (N ω) ∧
      Integrable (fun z => G z (N ω)) (intensity 2 α) :=
  ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hG.meas (by simp) hG.pred hG.finite

theorem integrable (hG : First N P α G) (hN : SatisfiesMecke N P (intensity 2 α)) :
    Integrable (fun ω => compInt G (intensity 2 α) (N ω)) P :=
  ⟨(measurable_compInt_kernel N hG.meas).aestronglyMeasurable,
    (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ) hG.meas (by simp) hG.pred).trans_lt
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hG.finite).lt_top⟩

theorem sub_ae (hG : First N P α G) (hH : First N P α H)
    (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, compInt (fun z n => G z n - H z n) (intensity 2 α) (N ω) =
      compInt G (intensity 2 α) (N ω) - compInt H (intensity 2 α) (N ω) := by
  filter_upwards [hG.ae_integrable hN,hH.ae_integrable hN] with ω h₁ h₂
  exact compInt_sub h₁.1 h₂.1 h₁.2 h₂.2

end First

lemma single_insert (hN : SatisfiesMecke N P (intensity 2 α))
    (hm : Measurable f) (hi : Integrable f (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ z, single α f (N ω + Measure.dirac z) = single α f (N ω) + f z := by
  filter_upwards [ae_integrable_deterministic hN hm hi] with ω hω
  intro z
  simp only [single,compInt]
  rw [integral_add_measure hω (integrable_dirac (a:=z) (by simp)),integral_dirac]
  ring

omit [IsSFiniteKernel N] in
lemma finitize_insert (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ z, finitize (intensity 2 α) (N ω + Measure.dirac z) = N ω + Measure.dirac z := by
  have h : ∀ᵐ ω ∂P, ∀ k, N ω (finPart (intensity 2 α) k) < ∞ := ae_all_iff.mpr fun k =>
    ae_count_lt_top hN (measurableSet_finPart _ k) (measure_finPart_ne_top _ k)
  filter_upwards [h] with ω hω
  intro z
  refine finitize_apply_of_ne_top _ fun k => ?_
  rw [add_apply]
  exact ENNReal.add_ne_top.mpr ⟨(hω k).ne,measure_ne_top _ _⟩

lemma single_int (hN : SatisfiesMecke N P (intensity 2 α))
    (hm : Measurable f) (hi : Integrable f (intensity 2 α)) :
    Integrable (fun ω => single α f (N ω)) P := (First.const hm hi).integrable hN

lemma J_int (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (fun ω => J D α a b (N ω)) P :=
  single_int hN (q_meas D α a b) (q_int D hα h₂ ha hb)

lemma J_insert (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b) :
    ∀ᵐ ω ∂P, ∀ z, J D α a b (N ω + Measure.dirac z) = J D α a b (N ω) + q D α a b z :=
  single_insert hN (q_meas D α a b) (q_int D hα h₂ ha hb)

end NonlinearEW.Sharp
