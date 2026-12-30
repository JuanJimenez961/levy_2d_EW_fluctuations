import NonlinearEW.WhiteCoordinates
import NonlinearEW.Source.Gaussian.Carrier
import NonlinearEW.Source.Gaussian.Isonormal

/-!
# A single Gaussian white noise for the input and the stochastic convolution

The target law is realized on any filtered space carrying an isonormal family.
Linearity is used before taking laws, so repetitions and signed tests are allowed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : LevyIntegration.Noise d P} (W : ξ.Isonormal)

def l2 (B : Test d) : Lp ℝ 2 (LevyIntegration.base d) := (test_l2 B).toLp (test B)

def white (B : Test d) (ω : Ω) := W.W (l2 B) ω

theorem white_integral (B : Test d) :
    W.toGaussianWhite.Integral (LevyIntegration.deterministic (test B)) (white W B) :=
  W.integral_deterministic (test_meas B) (test_l2 B)

theorem white_meas (B : Test d) : Measurable (white W B) :=
  (Lp.stronglyMeasurable (W.W (l2 B))).measurable

theorem white_law {B : Test d} (h : future B) :
    P.map (white W B) = gaussianReal 0 B.variance := by
  rw [(white_integral W B).gaussian (test_meas B),test_variance h]

variable {ι : Type*} [Fintype ι]

theorem linear_ae {Y : ι → Lp ℝ 2 P} (r : ι → ℝ) :
    ⇑(∑ i, r i • Y i) =ᵐ[P] (fun ω => ∑ i, r i * Y i ω) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => r i • Y i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (r i) (Y i))] with ω he hi
  rw [he,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hi i

theorem l2_combo (B : ι → Test d) (r : ι → ℝ) :
    l2 (Joint.combined B r) = ∑ i, r i • l2 (B i) := by
  apply Lp.ext
  refine (test_l2 (Joint.combined B r)).coeFn_toLp.trans (EventuallyEq.trans ?_
    (linear_ae (Y:=fun i => l2 (B i)) r).symm)
  filter_upwards [ae_all_iff.mpr (fun i => (test_l2 (B i)).coeFn_toLp)] with y he
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => r i * a) (he i).symm

theorem white_combo (B : ι → Test d) (r : ι → ℝ) :
    white W (Joint.combined B r) =ᵐ[P] fun ω => ∑ i, r i * white W (B i) ω := by
  unfold white
  rw [l2_combo, map_sum]
  simp_rw [map_smul]
  exact linear_ae r

theorem white_joint_law [DecidableEq ι] (B : ι → Test d) (h : ∀ i, future (B i)) :
    P.map (Joint.vector fun i => white W (B i)) = multivariateGaussian 0 (Joint.gram B) := by
  let _ := ξ.isProbability
  apply Measure.ext_of_charFun
  funext r
  rw [Joint.gaussian_vector_char, Joint.vector_char (fun i => white_meas W (B i)),
    ← Measure.map_congr (white_combo W B r.ofLp),white_law W (future_combo h r.ofLp)]

theorem realize [DecidableEq ι] [IsProbabilityMeasure P]
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {P' : (n : ℕ) → Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
    {X : (n : ℕ) → Ω' n → EuclideanSpace ℝ ι}
    {B : ι → Test d} (h : ∀ i, future (B i))
    (hx : TendstoInDistribution X atTop id P' (multivariateGaussian 0 (Joint.gram B))) :
    TendstoInDistribution X atTop (Joint.vector fun i => white W (B i)) P' P := by
  have h' := (tendstoInDistribution_iff_tendsto_charFun hx.forall_aemeasurable
    hx.aemeasurable_limit).mp hx
  apply (tendstoInDistribution_iff_tendsto_charFun hx.forall_aemeasurable
    (Joint.vector_meas (fun i => white_meas W (B i))).aemeasurable).mpr
  intro r
  rw [white_joint_law W B h]
  simpa only [Measure.map_id] using h' r

end NonlinearEW.Transport
