import NonlinearEW.IsoWhite
import NonlinearEW.PositiveLimit
import NonlinearEW.WhiteEW

/-!
# Coupled Gaussian limit of the driving noise and the tested spatial solution
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Coupled

/-- Two copies of the constructed filtered white-noise space. -/
abbrev Ω := Canonical.Ω 2 × Canonical.Ω 2

abbrev probability : Measure Ω := (Canonical.probability 2).prod (Canonical.probability 2)

def W (F : Test 2) (ω : Ω) := Transport.white (Canonical.W 2) F ω.1

def W' (F : Test 2) (ω : Ω) := Transport.white (Canonical.W 2) F ω.2

/-- The additional independent Gaussian component has variance equal
to the excess over the linear response. -/
def output (g : ℝ) (D : Flat.Probe) (ω : Ω) :=
  W D.data.o.asTest ω + Real.sqrt (Positive.variance g - 1) * W' D.data.o.asTest ω

lemma W_meas (F : Test 2) : Measurable (W F) :=
  (Transport.white_meas (Canonical.W 2) F).comp measurable_fst

lemma W'_meas (F : Test 2) : Measurable (W' F) :=
  (Transport.white_meas (Canonical.W 2) F).comp measurable_snd

lemma output_meas (g : ℝ) (D : Flat.Probe) : Measurable (output g D) :=
  (W_meas _).add ((W'_meas _).const_mul _)

/-- Independence as processes, including arbitrary tests on each side. -/
theorem independent :
    IndepFun (fun ω F => W F ω) (fun ω F => W' F ω) probability :=
  indepFun_prod (Measurable.of_eval fun F => Transport.white_meas (Canonical.W 2) F)
    (Measurable.of_eval fun F => Transport.white_meas (Canonical.W 2) F)

lemma independent_pair (F B : Test 2) : IndepFun (W F) (W' B) probability :=
  indepFun_prod (Transport.white_meas (Canonical.W 2) F)
    (Transport.white_meas (Canonical.W 2) B)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ℝ} {F B : Test 2}

lemma W_law (hF : Transport.future F) : probability.map (W F) = gaussianReal 0 F.variance := by
  change probability.map (Transport.white (Canonical.W 2) F ∘ Prod.fst) = _
  rw [← Measure.map_map (Transport.white_meas _ _) measurable_fst,
    probability,Measure.map_fst_prod,measure_univ,one_smul,Transport.white_law _ hF]

lemma W'_law (hF : Transport.future F) : probability.map (W' F) = gaussianReal 0 F.variance := by
  change probability.map (Transport.white (Canonical.W 2) F ∘ Prod.snd) = _
  rw [← Measure.map_map (Transport.white_meas _ _) measurable_snd,
    probability,Measure.map_snd_prod,measure_univ,one_smul,Transport.white_law _ hF]

lemma W_combo (G : ι → Test 2) (c : ι → ℝ) :
    W (Joint.combined G c) =ᵐ[probability] fun ω => ∑ i, c i * W (G i) ω :=
  Measure.quasiMeasurePreserving_fst.ae (Transport.white_combo (Canonical.W 2) G c)

lemma W'_combo (G : ι → Test 2) (c : ι → ℝ) :
    W' (Joint.combined G c) =ᵐ[probability] fun ω => ∑ i, c i * W' (G i) ω :=
  Measure.quasiMeasurePreserving_snd.ae (Transport.white_combo (Canonical.W 2) G c)

lemma excess_nonneg (hg : g ∈ Ico 0 Positive.critical) : 0 ≤ Positive.variance g - 1 := by
  have h := Positive.strictMonoOn_variance.monotoneOn
    (show (0:ℝ) ∈ Ico 0 Positive.critical from ⟨le_rfl,Positive.critical_pos⟩) hg hg.1
  rw [Positive.variance_zero] at h
  exact sub_nonneg.mpr h

def addTest (B F : Test 2) := Joint.combined (fun i : Bool => cond i B F) (fun _ => 1)

@[simp] lemma addTest_val (B F : Test 2) (q : SpaceTime 2) :
    (addTest B F).val q = B.val q + F.val q := by
  simp [addTest,Joint.combined,Joint.combo]

lemma addTest_future (hB : Transport.future B) (hF : Transport.future F) :
    Transport.future (addTest B F) := by
  intro q h
  rw [addTest_val,hB q h,hF q h,add_zero]

lemma W_add (B F : Test 2) : W (addTest B F) =ᵐ[probability] fun ω => W B ω + W F ω := by
  simpa only [addTest,Fintype.sum_bool,Bool.cond_true,Bool.cond_false,one_mul] using
    W_combo (fun i : Bool => cond i B F) (fun _ => 1)

def response (D : κ → Flat.Probe) (d : κ → ℝ) :=
  Joint.combined (fun j => (D j).data.o.asTest) d

lemma response_future (D : κ → Flat.Probe) (d : κ → ℝ) : Transport.future (response D d) :=
  Transport.future_combo (fun j => Transport.future_flat (D j)) d

/-- Variance of the mixed projection. The square includes all cross
terms of the driving noise with the linear heat response. -/
def energy (g : ℝ) (F : Test 2) (D : κ → Flat.Probe) (d : κ → ℝ) : ℝ :=
  (∫ q, ((response D d).val q + F.val q)^2) +
    (Positive.variance g - 1) * (Positive.combinedEnergy D d : ℝ)

lemma energy_nonneg (hg : g ∈ Ico 0 Positive.critical) (_hF : Transport.future F)
    (D : κ → Flat.Probe) (d : κ → ℝ) : 0 ≤ energy g F D d :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (excess_nonneg hg)
    (NNReal.coe_nonneg _))

lemma independent_sum (hF : Transport.future F) (hB : Transport.future B) (a : ℝ) :
    probability.map (fun ω => W F ω + a * W' B ω) =
      gaussianReal 0 (F.variance + NNReal.mk (a ^ 2) (sq_nonneg _) * B.variance) := by
  let X := fun ω => a * W' B ω
  have hm : Measurable X := (W'_meas B).const_mul _
  have hi : IndepFun (W F) X probability :=
    (independent_pair F B).comp measurable_id (measurable_const.mul measurable_id)
  have hx : probability.map X =
      gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg _) * B.variance) := by
    change probability.map ((fun x => a * x) ∘ W' B) = _
    rw [←Measure.map_map (show Measurable (fun x : ℝ => a * x) by fun_prop) (W'_meas B),W'_law hB,
      gaussianReal_map_const_mul,mul_zero]
  change probability.map (W F + X) = _
  rw [hi.map_add_eq_map_conv_map (W_meas _) hm,W_law hF,hx,gaussianReal_conv_gaussianReal,add_zero]

lemma output_combo (g : ℝ) (D : κ → Flat.Probe) (d : κ → ℝ) :
    (fun ω => ∑ j, d j * output g (D j) ω) =ᵐ[probability]
      fun ω => W (response D d) ω + Real.sqrt (Positive.variance g - 1) * W' (response D d) ω := by
  filter_upwards [W_combo (fun j => (D j).data.o.asTest) d,
    W'_combo (fun j => (D j).data.o.asTest) d] with ω h h'
  rw [response,h,h',Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold output; ring

lemma energy_eq (hg : g ∈ Ico 0 Positive.critical) (hF : Transport.future F)
    (D : κ → Flat.Probe) (d : κ → ℝ) :
    (energy g F D d).toNNReal =
      (addTest (response D d) F).variance +
      NNReal.mk (Real.sqrt (Positive.variance g - 1) ^ 2) (sq_nonneg _) * (response D d).variance := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (energy_nonneg hg hF D d),NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mk,
    Real.sq_sqrt (excess_nonneg hg),energy]
  change _ = (∫ q, ((addTest (response D d) F).val q)^2) +
    (Positive.variance g - 1) * (Positive.combinedEnergy D d : ℝ)
  simp only [addTest_val]

/-- The law of one arbitrary input test plus a finite linear
combination of the spatial observations. -/
theorem scalar_law (hg : g ∈ Ico 0 Positive.critical) (hF : Transport.future F)
    (D : κ → Flat.Probe) (d : κ → ℝ) :
    probability.map (fun ω => W F ω + ∑ j, d j * output g (D j) ω) =
      gaussianReal 0 (energy g F D d).toNNReal := by
  rw [energy_eq hg hF,←independent_sum (addTest_future (response_future D d) hF)
    (response_future D d)]
  apply Measure.map_congr
  filter_upwards [output_combo g D d,W_add (response D d) F] with ω hw hs
  rw [hw,hs]
  ring

/-- All scalar projections of the joint input and output, including
repeated tests and singular covariance matrices. -/
theorem projected_law (hg : g ∈ Ico 0 Positive.critical) (G : ι → Test 2)
    (hG : ∀ i, Transport.future (G i)) (c : ι → ℝ) (D : κ → Flat.Probe) (d : κ → ℝ) :
    probability.map (fun ω => (∑ i, c i * W (G i) ω) + ∑ j, d j * output g (D j) ω) =
      gaussianReal 0 (energy g (Joint.combined G c) D d).toNNReal := by
  rw [←scalar_law hg (Transport.future_combo hG c)]
  apply Measure.map_congr
  filter_upwards [W_combo G c] with ω hω
  rw [hω]

lemma gaussian_char {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    charFun (gaussianReal 0 v.toNNReal) t = (Real.exp (-v * t^2 / 2) : ℂ) := by
  rw [charFun_gaussianReal,Real.coe_toNNReal _ hv,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem scalar_char (hg : g ∈ Ico 0 Positive.critical) (hF : Transport.future F)
    (D : κ → Flat.Probe) (d : κ → ℝ) (t : ℝ) :
    charFun (probability.map (fun ω => W F ω + ∑ j, d j * output g (D j) ω)) t =
      (Real.exp (-energy g F D d * t^2 / 2) : ℂ) := by
  rw [scalar_law hg hF,gaussian_char (energy_nonneg hg hF D d)]

theorem projected_char (hg : g ∈ Ico 0 Positive.critical) (G : ι → Test 2)
    (hG : ∀ i, Transport.future (G i)) (c : ι → ℝ) (D : κ → Flat.Probe) (d : κ → ℝ) (t : ℝ) :
    charFun (probability.map
      (fun ω => (∑ i, c i * W (G i) ω) + ∑ j, d j * output g (D j) ω)) t =
      (Real.exp (-energy g (Joint.combined G c) D d * t^2 / 2) : ℂ) := by
  rw [projected_law hg G hG,gaussian_char (energy_nonneg hg (Transport.future_combo hG c) D d)]

omit [Fintype ι] [Fintype κ] in
lemma joint_meas (g : ℝ) (G : ι → Test 2) (D : κ → Flat.Probe) (i : ι ⊕ κ) :
    Measurable (Sum.elim (fun k => W (G k)) (fun j => output g (D j)) i) := by
  rcases i with i|j
  · exact W_meas (G i)
  · exact output_meas g (D j)

theorem vector_char (hg : g ∈ Ico 0 Positive.critical) (G : ι → Test 2)
    (hG : ∀ i, Transport.future (G i)) (D : κ → Flat.Probe) (r : EuclideanSpace ℝ (ι ⊕ κ)) :
    charFun (probability.map (Joint.vector
      (Sum.elim (fun i => W (G i)) (fun j => output g (D j))))) r =
      charFun (gaussianReal 0 (energy g (Joint.combined G (fun i => r (.inl i))) D
        (fun j => r (.inr j))).toNNReal) 1 := by
  rw [Joint.vector_char (joint_meas g G D)]
  simp_rw [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [projected_law hg G hG]

theorem W_joint_law [DecidableEq ι] (G : ι → Test 2) (hG : ∀ i, Transport.future (G i)) :
    probability.map (Joint.vector fun i => W (G i)) = multivariateGaussian 0 (Joint.gram G) := by
  apply Measure.ext_of_charFun
  funext r
  rw [Joint.gaussian_vector_char,Joint.vector_char (fun _ => W_meas _),
    ←Measure.map_congr (W_combo G r.ofLp),W_law (Transport.future_combo hG r.ofLp)]

theorem W'_joint_law [DecidableEq ι] (G : ι → Test 2) (hG : ∀ i, Transport.future (G i)) :
    probability.map (Joint.vector fun i => W' (G i)) = multivariateGaussian 0 (Joint.gram G) := by
  apply Measure.ext_of_charFun
  funext r
  rw [Joint.gaussian_vector_char,Joint.vector_char (fun _ => W'_meas _),
    ←Measure.map_congr (W'_combo G r.ofLp),W'_law (Transport.future_combo hG r.ofLp)]

lemma output_projection (hg : g ∈ Ico 0 Positive.critical) (D : κ → Flat.Probe) (d : κ → ℝ) :
    probability.map (fun ω => ∑ j, d j * output g (D j) ω) =
      gaussianReal 0 ((Positive.variance g).toNNReal * Positive.combinedEnergy D d) := by
  rw [Measure.map_congr (output_combo g D d),
    independent_sum (response_future D d) (response_future D d)]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_mk,
    Real.sq_sqrt (excess_nonneg hg),Real.coe_toNNReal _ (Positive.variance_pos hg).le]
  change (Positive.combinedEnergy D d : ℝ) +
    (Positive.variance g - 1) * (Positive.combinedEnergy D d : ℝ) = _
  ring

/-- Marginalizing out the input gives precisely the EW covariance. -/
theorem output_law [DecidableEq κ] (hg : g ∈ Ico 0 Positive.critical) (D : κ → Flat.Probe) :
    probability.map (Joint.vector fun j => output g (D j)) =
      multivariateGaussian 0 (Matrix.of fun i j =>
        Positive.variance g * ∫ q, (D i).phi q * (D j).phi q) := by
  apply Measure.ext_of_charFun
  funext r
  rw [Joint.vector_char (fun _ => output_meas g _),output_projection hg,
    Positive.scaled_gaussian_char D r hg]

end NonlinearEW.Coupled
