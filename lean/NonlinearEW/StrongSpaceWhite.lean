import NonlinearEW.StrongSpaceLaw

/-!
# One white noise represents the full positive-strength spatial limit
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
variable {g₀ : ℝ} {ht : ∀ i, 0 < T i}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ : LevyIntegration.Noise 2 P'}

def amplitude (g₀ : ℝ) := Real.sqrt (Positive.variance g₀)

lemma amplitude_pos (hg₀ : g₀ ∈ Ico 0 Positive.critical) : 0 < amplitude g₀ :=
  Real.sqrt_pos.mpr (Positive.variance_pos hg₀)

lemma amplitude_sq (hg₀ : g₀ ∈ Ico 0 Positive.critical) :
    amplitude g₀ ^ 2 = Positive.variance g₀ :=
  Real.sq_sqrt (Positive.variance_pos hg₀).le

def weighted (g₀ : ℝ) (B : Flat.Probe) :=
  Joint.combined (fun _ : Unit => B.data.o.asTest) (fun _ => amplitude g₀)

lemma weighted_val (g₀ : ℝ) (B : Flat.Probe) (q : SpaceTime 2) :
    (weighted g₀ B).val q = amplitude g₀ * B.phi q := by
  simp [weighted,Joint.combined,Joint.combo,B.kernel]

lemma weighted_future (g₀ : ℝ) (B : Flat.Probe) : Transport.future (weighted g₀ B) := by
  intro q hq
  have hh := Transport.future_flat B q hq
  rw [B.kernel] at hh
  rw [weighted_val,hh,mul_zero]

variable (W : ξ.Isonormal)

def ew (g₀ : ℝ) (B : Flat.Probe) (ω : Ω') := amplitude g₀ * Transport.ew W B ω

lemma ew_meas (g₀ : ℝ) (B : Flat.Probe) : Measurable (ew W g₀ B) :=
  measurable_const.mul (Transport.white_meas W _)

lemma weighted_white (g₀ : ℝ) (B : Flat.Probe) :
    Transport.white W (weighted g₀ B) =ᵐ[P'] ew W g₀ B := by
  filter_upwards [Transport.white_combo W (fun _ : Unit => B.data.o.asTest)
    (fun _ => amplitude g₀)] with ω hω
  simpa [weighted,ew,Transport.ew] using hω

lemma weighted_gram (hg₀ : g₀ ∈ Ico 0 Positive.critical)
    {J : Type*} (B : J → Flat.Probe) :
    Joint.gram (fun j => weighted g₀ (B j)) =
      Matrix.of fun i j => Positive.variance g₀ * ∫ q, (B i).phi q * (B j).phi q := by
  ext i j
  simp only [Joint.gram,Matrix.of_apply,weighted_val]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [←amplitude_sq hg₀]
  ring

lemma white_law (hg₀ : g₀ ∈ Ico 0 Positive.critical)
    {J : Type*} [Fintype J] [DecidableEq J] (B : J → Flat.Probe) :
    P'.map (Joint.vector fun j => ew W g₀ (B j)) = gaussian g₀ B := by
  have he : Joint.vector (fun j => ew W g₀ (B j)) =ᵐ[P']
      Joint.vector (fun j => Transport.white W (weighted g₀ (B j))) := by
    filter_upwards [ae_all_iff.mpr (fun j => weighted_white W g₀ (B j))] with ω hω
    ext j
    exact (hω j).symm
  rw [Measure.map_congr he,Transport.white_joint_law W _ (fun j => weighted_future _ _)]
  rw [weighted_gram hg₀ B]

lemma LimitLaw.white_aux {μ : Measure (State ι κ r)} (hμ : LimitLaw g₀ ht D μ)
    (hg₀ : g₀ ∈ Ico 0 Positive.critical) {J : Type (max u w)} [Fintype J]
    (c : J → Choice ι κ) :
    μ.map (Joint.vector (read ∘ c)) =
      P'.map (Joint.vector fun j => ew W g₀ (probe ht D (c j))) := by
  classical
  exact (hμ c).trans (white_law W hg₀ _).symm


/-- All joint projections, with repeated times and tests allowed, use
the same isonormal white noise. -/
lemma LimitLaw.white [Countable ι] [Countable κ] {μ : Measure (State ι κ r)} (hμ : LimitLaw g₀ ht D μ)
    (hg₀ : g₀ ∈ Ico 0 Positive.critical) {J : Type*} [Fintype J]
    (c : J → Choice ι κ) :
    μ.map (Joint.vector (read ∘ c)) =
      P'.map (Joint.vector fun j => ew W g₀ (probe ht D (c j))) := by
  let J' := ULift.{max u w} (Fin (Fintype.card J))
  let e : J ≃ J' := (Fintype.equivFin J).trans Equiv.ulift.symm
  let f (x : EuclideanSpace ℝ J') := Joint.vector (fun j x => x (e j)) x
  have hm : Measurable f := Joint.vector_meas fun j =>
    (PiLp.continuous_apply _ _ _).measurable
  have he := congrArg (Measure.map f) (hμ.white_aux W hg₀ (c ∘ e.symm))
  rw [Measure.map_map hm (continuous_vector _).measurable,
    Measure.map_map hm (Joint.vector_meas fun j => ew_meas W _ _)] at he
  simpa only [f,Joint.vector,Function.comp_def,WithLp.ofLp_toLp,Equiv.symm_apply_apply] using! he

end NonlinearEW.StrongSpace
