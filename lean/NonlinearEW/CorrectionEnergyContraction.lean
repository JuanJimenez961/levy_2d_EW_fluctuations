import NonlinearEW.CorrectionEnergySchur

/-!
# The contraction bound in (Rfour)

The two orientations of the retained kernel are controlled by the same
positive integral bounds. The estimate holds at zero lower cutoff for
every mark ceiling M ≥ 1 and does not require a small coupling.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open NonlinearEW.Sharp.Correction

def contracted (α β M : ℝ) (z : Z) :=
  ∫ y, symmetricKept D α β M z y * q D α 0 (ceiling α M) y ∂intensity 2 α

def contractionConstant (M : ℝ) :=
  4 * contraction D M * linkBound D M * (phiMass D * M)

lemma symmetricKept_meas (α β M : ℝ) :
    Measurable (uncurry (symmetricKept D α β M)) := by
  have ha {L : Z → Z → ℝ} (hm : Measurable (uncurry L)) :
      Measurable (uncurry (fun x y => L x y + L y x)) := hm.add (hm.comp measurable_swap)
  exact ha (kept_meas D α β 0 (ceiling α M) (gap α))

lemma contracted_meas (α β M : ℝ) : Measurable (contracted D α β M) :=
  (((symmetricKept_meas D α β M).mul
    ((q_meas D α 0 (ceiling α M)).comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

lemma symmetricKept_abs (α β M : ℝ) (z y : Z) :
    |symmetricKept D α β M z y| =
      |kept D α β 0 (ceiling α M) (gap α) z y| +
      |kept D α β 0 (ceiling α M) (gap α) y z| := by
  have he (u v : Z) (h : u.1 ≤ v.1) :
      kept D α β 0 (ceiling α M) (gap α) u v = 0 := by
    simp [kept,K_before D α β 0 (ceiling α M) u v h]
  rcases le_total z.1 y.1 with h|h
  · simp [symmetricKept,he z y h]
  · simp [symmetricKept,he y z h]

include hα h₂ hβ hM

lemma symmetric_control (z : Z) :
    Budget (intensity 2 α)
      (fun y => |symmetricKept D α β M z y| * |q D α 0 (ceiling α M) y|)
      (2 * contraction D M * fluctScale α β * mark α 0 (ceiling α M) z.2.2) ∧
    Budget (intensity 2 α)
      (fun y => |symmetricKept D α β M y z| * mark α 0 (ceiling α M) y.2.2)
      (2 * linkBound D M * fluctScale α β * mark α 0 (ceiling α M) z.2.2) := by
  let b := ceiling α M
  let L := kept D α β 0 b (gap α)
  have hr : Side D α β 0 b z (L z) :=
    smaller D (row_side D hα h₂ le_rfl β b z) (kept_le D α β 0 b (gap α) z)
  have hc : Side D α β 0 b z (fun y => L y z) :=
    smaller D (col_side D hα h₂ hβ le_rfl b z) (fun y => kept_le D α β 0 b (gap α) y z)
  have hm := kept_meas D α β 0 b (gap α)
  have hh {K : Z → Z → ℝ} (h : Measurable (uncurry K)) :
      Measurable (K z) ∧ Measurable (fun y => K y z) :=
    ⟨h.comp (measurable_const.prodMk measurable_id),h.comp (measurable_id.prodMk measurable_const)⟩
  obtain ⟨hm₁,hm₂⟩ := hh hm
  have hi : Budget (intensity 2 α) (fun y => |L z y| * |q D α 0 b y|)
      (contraction D M * fluctScale α β * mark α 0 b z.2.2) :=
    hr.contract hα h₂ hβ le_rfl hM le_rfl hm₁
  have hj : Budget (intensity 2 α) (fun y => |L y z| * |q D α 0 b y|)
      (contraction D M * fluctScale α β * mark α 0 b z.2.2) :=
    hc.contract hα h₂ hβ le_rfl hM le_rfl hm₂
  have hw : Budget (intensity 2 α) (fun y => |L z y| * mark α 0 b y.2.2)
      (linkBound D M * fluctScale α β * mark α 0 b z.2.2) :=
    contract_mark D hr hα h₂ hβ le_rfl hM le_rfl hm₁
  have hw' : Budget (intensity 2 α) (fun y => |L y z| * mark α 0 b y.2.2)
      (linkBound D M * fluctScale α β * mark α 0 b z.2.2) :=
    contract_mark D hc hα h₂ hβ le_rfl hM le_rfl hm₂
  have he (C : ℝ) : 2*C*fluctScale α β*mark α 0 b z.2.2 =
      C*fluctScale α β*mark α 0 b z.2.2 + C*fluctScale α β*mark α 0 b z.2.2 := by ring
  simp only [symmetricKept_abs,add_mul]
  dsimp only [b] at he
  rw [he (contraction D M),he (linkBound D M)]
  exact ⟨hi.add hj,hw'.add hw⟩

theorem contracted_square :
    Integrable (fun z => contracted D α β M z ^ 2) (intensity 2 α) ∧
    (∫ z, contracted D α β M z ^ 2 ∂intensity 2 α) ≤
      contractionConstant D M * fluctScale α β ^ 2 := by
  have hm := zero_le_one.trans hM
  have hs := fluctScale_pos hα h₂ hβ
  have hu : 0 ≤ 2 * contraction D M * fluctScale α β := by positivity [contraction_nn D hm]
  have hv : 0 ≤ 2 * linkBound D M * fluctScale α β := by positivity [linkBound_nn D hm]
  have hh := contraction_test (μ:=intensity 2 α) (symmetricKept_meas D α β M)
    (q_meas D α 0 (ceiling α M)) (wt_meas α 0 (ceiling α M))
    (fun z => mark_nn hα h₂ le_rfl _ z.2.2) hu hv
    (T:=phiMass D*M) (q_mark_one D hα h₂ le_rfl hM le_rfl)
    (fun z => (symmetric_control D hα h₂ hβ hM z).1)
    (fun z => (symmetric_control D hα h₂ hβ hM z).2)
  exact ⟨hh.1,hh.2.trans_eq (by unfold contractionConstant;ring)⟩

/-- Absolute contraction for the two mixed terms in the characteristic
function. Taking the absolute value before integrating rules out cancellation
when the spatial test changes sign. The bound includes integrability. -/
theorem absolute_contraction_square :
    Budget (intensity 2 α)
      (fun z => (∫ y, |symmetricKept D α β M z y * q D α 0 (ceiling α M) y|
        ∂intensity 2 α) ^ 2)
      (contractionConstant D M * fluctScale α β ^ 2) := by
  have hm := zero_le_one.trans hM
  have hs := fluctScale_pos hα h₂ hβ
  have hu : 0 ≤ 2 * contraction D M * fluctScale α β := by positivity [contraction_nn D hm]
  have hv : 0 ≤ 2 * linkBound D M * fluctScale α β := by positivity [linkBound_nn D hm]
  have hh := contraction_test (μ := intensity 2 α)
    (L := fun z y => |symmetricKept D α β M z y|)
    (f := fun y => |q D α 0 (ceiling α M) y|)
    (symmetricKept_meas D α β M).norm (q_meas D α 0 (ceiling α M)).norm
    (wt_meas α 0 (ceiling α M)) (fun z => mark_nn hα h₂ le_rfl _ z.2.2) hu hv
    (T := phiMass D * M)
    (by simp only [abs_abs]
        exact q_mark_one D hα h₂ le_rfl hM le_rfl)
    (fun z => by simpa only [abs_abs] using (symmetric_control D hα h₂ hβ hM z).1)
    (fun z => by simpa only [abs_abs] using (symmetric_control D hα h₂ hβ hM z).2)
  simp only [abs_mul]
  exact ⟨hh.1, hh.2.trans_eq (by unfold contractionConstant; ring)⟩

/-- The second estimate in (Rfour), with the actual L² norm of the contraction. -/
theorem retained_contraction :
    MemLp (contracted D α β M) 2 (intensity 2 α) ∧
    (eLpNorm (contracted D α β M) 2 (intensity 2 α)).toReal ≤
      Real.sqrt (contractionConstant D M) * fluctScale α β := by
  have hi := contracted_square D hα h₂ hβ hM
  have hm := (contracted_meas D α β M).aestronglyMeasurable (μ:=intensity 2 α)
  have hM' := zero_le_one.trans hM
  have hC : 0 ≤ contractionConstant D M := by
    unfold contractionConstant
    positivity [contraction_nn D hM',linkBound_nn D hM',phiMass_nn D]
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi.1,?_⟩
  have hh := Real.sqrt_le_sqrt hi.2
  rw [square_as_energy hm,energy_eq hm,ENNReal.toReal_pow,
    Real.sqrt_sq ENNReal.toReal_nonneg,Real.sqrt_mul hC,
    Real.sqrt_sq (fluctScale_pos hα h₂ hβ).le] at hh
  exact hh

end NonlinearEW.Sharp.Expansion
