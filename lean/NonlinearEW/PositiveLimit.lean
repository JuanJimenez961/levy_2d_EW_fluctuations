import NonlinearEW.PositiveLipLimit

/-!
# Subcritical convergence of flat spatial observations

All observations use the same Poisson noise, with no lower bound on the
limiting covariance matrix. Zero strength uses the weak-coupling limit.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real
open NonlinearEW.Positive.Normal
open NonlinearEW.White (Profile)
variable {ι : Type*} [Fintype ι] {α β κ : ℕ → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)] {g : ℝ}


theorem common_horizon (d : ι → Flat.Probe) :
    ∃ T : ℝ, 0 < T ∧ ∀ i, (d i).t ≤ T := by
  have h : 0 ≤ ∑ i, (d i).t := Finset.sum_nonneg fun i _ => (d i).ht.le
  refine ⟨(∑ i, (d i).t)+1,by positivity,fun i => ?_⟩
  exact (Finset.single_le_sum (f := fun i => (d i).t) (fun i _ => (d i).ht.le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)

theorem projected_limit (d : ι → Flat.Probe) (c : ι → ℝ)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) (hg : g ∈ Set.Ioo 0 critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 g)) :
    TendstoInDistribution (fun n => observed d c (N n) (α n) (β n))
      atTop id P (gaussianReal 0 ((variance g).toNNReal * combinedEnergy d c)) := by
  obtain ⟨T,hT,ht⟩ := common_horizon d
  obtain ⟨G,hgG,hG⟩ := exists_between hg.2
  obtain ⟨s⟩ := schedule_exists (show G ∈ Set.Ioo 0 critical from ⟨hg.1.trans hgG,hG⟩)
    hT le_rfl zero_lt_one
  have htau : Tendsto (fun n => 2-α n) atTop (𝓝[>] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.const_sub (2:ℝ),
      Eventually.of_forall fun n => sub_pos.mpr (hb n)⟩
  have hv := ((variance_continuous hg).tendsto.comp hl).mul_const (combinedEnergy d c : ℝ)
  have he := (s.rate_tendsto (g/2) d c).comp htau
  have hp := variance_pos (show g ∈ Set.Ico 0 critical from ⟨hg.1.le,hg.2⟩)
  have h₀ := half_pos hg.1
  refine law_of_lip_bound (fun n => observed_meas d c (N n) (α n) (β n)) _
    (u := fun n => variance (α n * β n ^ α n / (2-α n)^2) * (combinedEnergy d c : ℝ))
    (by rw [NNReal.coe_mul,Real.coe_toNNReal _ hp.le]; exact hv) he ?_
  intro f hf
  filter_upwards [htau.eventually (s.ready_eventually h₀),
    hl.eventually (lt_mem_nhds (half_lt_self hg.1)),
    hl.eventually (gt_mem_nhds hgG)] with n hr h₁ h₂
  have hn := sub_pos.mpr (hb n)
  exact s.estimate (hr (α n) (β n) _ rfl (hβ n)
    (by simpa only [Real.rpow_zero,mul_one] using (le_of_lt h₁)) (le_of_lt h₂)
    (div_mul_cancel₀ _ (by positivity)).symm) (hN n) d c ht hf

theorem scalar_limit (D : Flat.Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) (hg : g ∈ Set.Ico 0 critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 g)) :
    TendstoInDistribution (fun n => D.fluctuation (N n) (α n) (β n))
      atTop id P (gaussianReal 0 ((variance g).toNNReal * D.data.o.asTest.variance)) := by
  rcases hg.1.eq_or_lt with h₀|h₀
  · subst g
    simpa only [Flat.Probe.normalization,variance_zero,Real.toNNReal_one,one_mul] using
      D.data.affine_gaussian D.affine hN ha hb hβ h hl
  have hp := projected_limit (fun _ : Unit => D) (fun _ => 1) hN hb hβ h ⟨h₀,hg.2⟩ hl
  have he : combinedEnergy (fun _ : Unit => D) (fun _ => 1) = D.data.o.asTest.variance := by
    apply NNReal.eq
    simp [combinedEnergy,Joint.combined,Joint.combo,Test.variance]
  rw [he] at hp
  unfold observed at hp
  simpa using hp

variable [DecidableEq ι]

theorem scaled_gaussian_char (d : ι → Flat.Probe) (r : EuclideanSpace ℝ ι)
    (hg : g ∈ Set.Ico 0 critical) :
    charFun (multivariateGaussian 0
        (Matrix.of fun i j => variance g * ∫ q, (d i).phi q * (d j).phi q)) r =
      charFun (gaussianReal 0 ((variance g).toNNReal * combinedEnergy d r.ofLp)) 1 := by
  let B := fun i => (d i).data.o.asTest
  have hv := (variance_pos hg).le
  have he : (Matrix.of fun i j => variance g * ∫ q, (d i).phi q * (d j).phi q) =
      variance g • Joint.gram B := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Joint.gram,B,Flat.Probe.kernel]
  rw [he,charFun_multivariateGaussian ((Joint.gram_psd B).smul hv),
    charFun_gaussianReal,inner_zero_right,Matrix.smul_mulVec,dotProduct_smul,
    ← Joint.variance_eq,NNReal.coe_mul,Real.coe_toNNReal _ hv]
  simp [combinedEnergy,B]

/-- The joint law of all the spatial probes, including a singular limit. -/
theorem joint_limit (D : ι → Flat.Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) (hg : g ∈ Set.Ico 0 critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 g)) :
    TendstoInDistribution
      (fun n => Joint.vector fun i => (D i).fluctuation (N n) (α n) (β n))
      atTop id P (multivariateGaussian 0
        (Matrix.of fun i j => variance g * ∫ q, (D i).phi q * (D j).phi q)) := by
  rcases hg.1.eq_or_lt with h₀|h₀
  · subst g
    simpa only [variance_zero,one_mul] using Flat.joint_limit D hN ha hb hβ h hl
  have hm := fun n i => fluctuation_meas (D i) (N n) (α n) (β n)
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (Joint.vector_meas (hm n)).aemeasurable) aemeasurable_id ?_
  intro r
  have hp := (projected_limit D r.ofLp hN hb hβ h ⟨h₀,hg.2⟩ hl).tendsto_charFun 1
  rw [Measure.map_id] at hp
  rw [Measure.map_id,scaled_gaussian_char D r hg]
  exact hp.congr fun n => (Joint.vector_char (hm n) r).symm

end NonlinearEW.Positive
