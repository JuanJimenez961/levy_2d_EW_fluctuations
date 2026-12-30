import NonlinearEW.Transfer
import NonlinearEW.JointImports

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology NNReal
noncomputable section
namespace NonlinearEW
namespace Joint

variable {ι : Type*} [Fintype ι] {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}


/-- A vector of tests may include different times and different initial data. -/
def gram (B : ι → Test d) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ q, (B i).val q * (B j).val q

lemma cross_int (B C : Test d) : Integrable (fun q => B.val q * C.val q) := by
  refine (B.sq.add C.sq).mono' (B.meas.mul C.meas).aestronglyMeasurable ?_
  filter_upwards with q
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (B.val q+C.val q),sq_nonneg (B.val q),sq_nonneg (C.val q)]
  · nlinarith [sq_nonneg (B.val q-C.val q),sq_nonneg (B.val q),sq_nonneg (C.val q)]

def combo (B : ι → Test d) (r : ι → ℝ) (q : SpaceTime d) :=
  ∑ i, r i * (B i).val q

def term (B : ι → Test d) (r : ι → ℝ) (i j : ι) (q : SpaceTime d) :=
  r i * (r j * ((B i).val q * (B j).val q))

omit [Fintype ι] in
lemma int_term (B : ι → Test d) (r : ι → ℝ) (i j : ι) :
    Integrable (term B r i j) :=
  ((cross_int (B i) (B j)).const_mul (r j)).const_mul (r i)

lemma combo_sq (B : ι → Test d) (r : ι → ℝ) (q : SpaceTime d) :
    (combo B r q)^2 = ∑ i, ∑ j, term B r i j q := by
  rw [combo,sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold term; ring

def combined (B : ι → Test d) (r : ι → ℝ) : Test d where
  val := combo B r
  meas := Finset.measurable_fun_sum _ fun i _ => (B i).meas.const_mul (r i)
  int := integrable_finsetSum _ fun i _ => (B i).int.const_mul (r i)
  sq := by
    simp_rw [combo_sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int_term B r i j

lemma variance_eq (B : ι → Test d) (r : ι → ℝ) :
    ((combined B r).variance : ℝ) = r ⬝ᵥ (gram B).mulVec r := by
  change (∫ q, (combo B r q)^2) = _
  simp_rw [combo_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => int_term B r i j))]
  unfold dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => int_term B r i j),dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term,integral_const_mul,gram,Matrix.of_apply]
  ring

lemma gram_psd (B : ι → Test d) : (gram B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    exact integral_congr_ae (ae_of_all _ fun q => mul_comm _ _)
  · intro r
    rw [star_trivial,← variance_eq]
    exact NNReal.coe_nonneg _

end Joint
end NonlinearEW
