import NonlinearEW.Flat
import LevyIntegration.Noise

/-! Coordinates of positive-time tests on the two space-time domains. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

variable {d : ℕ}

def times (d : ℕ) : Set (SpaceTime d) := Ioi (0:ℝ) ×ˢ univ

def coordinates (d : ℕ) : SpaceTime d ≃ᵐ LevyIntegration.ST d :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ))

theorem preserving (d : ℕ) :
    MeasurePreserving (coordinates d) (volume.restrict (times d)) (LevyIntegration.base d) := by
  rw [times, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin d))

def test (B : Test d) (y : LevyIntegration.ST d) := B.val ((coordinates d).symm y)

theorem test_meas (B : Test d) : Measurable (test B) := B.meas.comp (coordinates d).symm.measurable

theorem test_int (B : Test d) : Integrable (test B) (LevyIntegration.base d) :=
  ((preserving d).symm.integrable_comp_emb (coordinates d).symm.measurableEmbedding).mpr
    B.int.restrict

theorem test_sq (B : Test d) : Integrable (fun y => test B y ^ 2) (LevyIntegration.base d) :=
  ((preserving d).symm.integrable_comp_emb (g:=fun y => B.val y ^ 2)
    (coordinates d).symm.measurableEmbedding).mpr B.sq.restrict

theorem test_l2 (B : Test d) : MemLp (test B) 2 (LevyIntegration.base d) :=
  (memLp_two_iff_integrable_sq (test_meas B).aestronglyMeasurable).mpr (test_sq B)

def future (B : Test d) := ∀ q : SpaceTime d, q.1 ≤ 0 → B.val q = 0

theorem future_flat (D : Flat.Probe) : future D.data.o.asTest := by
  intro q h
  rw [D.kernel,Flat.Probe.phi, ite_eq_right (fun hs => not_lt.mpr h hs.1)]

theorem future_combo {ι : Type*} [Fintype ι] {B : ι → Test d} (h : ∀ i, future (B i))
    (r : ι → ℝ) : future (Joint.combined B r) := by
  intro q hq
  simp [Joint.combined, Joint.combo, fun i => h i q hq]

theorem test_variance {B : Test d} (h : future B) :
    Real.toNNReal (∫ y, test B y ^ 2 ∂LevyIntegration.base d) = B.variance := by
  have he : (∫ y, test B y ^ 2 ∂LevyIntegration.base d) =
      ∫ y, B.val y ^ 2 := by
    rw [← (preserving d).integral_comp (coordinates d).measurableEmbedding]
    simp only [test, MeasurableEquiv.symm_apply_apply]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [h y (le_of_not_gt fun hp => hy ⟨hp,mem_univ _⟩),sq,zero_mul]
  rw [he]
  exact NNReal.eq (Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _))

end NonlinearEW.Transport
