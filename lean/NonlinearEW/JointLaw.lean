import NonlinearEW.LinearTest

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology NNReal
noncomputable section
namespace NonlinearEW
namespace Joint

variable {ι : Type*} [Fintype ι] {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}


def vector (Y : ι → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => Y i ω)

omit [Fintype ι] in
theorem vector_meas {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) :
    Measurable (vector Y) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (f:=fun ω i => Y i ω) hY)

omit [IsProbabilityMeasure P] in
theorem vector_char {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (r : EuclideanSpace ℝ ι) :
    charFun (P.map (vector Y)) r = charFun (P.map (fun ω => ∑ i, r i * Y i ω)) 1 := by
  have hm : Measurable (fun ω => ∑ i, r i * Y i ω) :=
    Finset.measurable_fun_sum _ fun i _ => (hY i).const_mul _
  rw [charFun_apply, integral_map (vector_meas hY).aemeasurable (by fun_prop),
    charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [real_inner_comm, PiLp.inner_apply,Complex.ofReal_one,one_mul]
  simp only [Real.inner_apply,vector,WithLp.ofLp_toLp]

variable [DecidableEq ι]

theorem gaussian_vector_char (B : ι → Test d) (r : EuclideanSpace ℝ ι) :
    charFun (multivariateGaussian 0 (gram B)) r =
    charFun (gaussianReal 0 (combined B r.ofLp).variance) 1 := by
  rw [charFun_multivariateGaussian (gram_psd B),charFun_gaussianReal,inner_zero_right]
  simp only [Complex.ofReal_zero,zero_mul,Complex.ofReal_one,one_pow,mul_one,zero_sub]
  rw [← variance_eq]
  simp


section Limits
variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
  {X Y : ι → (n : ℕ) → Ω n → ℝ}

omit [DecidableEq ι] [∀ n, IsProbabilityMeasure (P n)] in
theorem projection_l1 (r : ι → ℝ)
    (hi : ∀ i n, Integrable (Y i n - X i n) (P n))
    (he : ∀ i, Tendsto (fun n => ∫ ω, |Y i n ω-X i n ω| ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |(∑ i, r i * Y i n ω) - (∑ i, r i * X i n ω)| ∂P n)
      atTop (𝓝 0) := by
  have hu := tendsto_finsetSum Finset.univ (fun i _ => (he i).const_mul |r i|)
  simp only [mul_zero,Finset.sum_const_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => integral_nonneg fun ω => abs_nonneg _) ?_
  intro n
  have hj (i : ι) : Integrable (fun ω => |r i| * |Y i n ω - X i n ω|) (P n) :=
    (hi i n).abs.const_mul _
  refine le_trans ?_ ((integral_finsetSum _ (fun i _ => hj i)).trans
    (Finset.sum_congr rfl fun i _ => integral_const_mul _ _)).le
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
    (integrable_finsetSum _ fun i _ => hj i) (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← Finset.sum_sub_distrib]
  simpa only [← mul_sub,abs_mul] using
    (Finset.abs_sum_le_sum_abs (fun i => r i * (Y i n ω-X i n ω)) Finset.univ)


/-- A joint law against finitely many signed space-time tests.
The limiting covariance may be singular. -/
theorem joint_of_comparison (B : ι → Test d)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2) (h : Tendsto α atTop (𝓝 2))
    (hX : ∀ i n, IsIntegral (B i) (α n) (N n) (P n) (X i n))
    (hY : ∀ i n, Measurable (Y i n)) (hi : ∀ i n, Integrable (Y i n) (P n))
    (he : ∀ i, Tendsto (fun n => ∫ ω, |Y i n ω - X i n ω| ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => vector (fun i => Y i n))
      atTop id P (multivariateGaussian 0 (gram B)) := by
  apply TendstoInDistribution.of_tendsto_charFun
    (fun n => (vector_meas fun i => hY i n).aemeasurable) aemeasurable_id
  intro r
  let V := fun (n : ℕ) (ω : Ω n) => ∑ i, r i * X i n ω
  let U := fun (n : ℕ) (ω : Ω n) => ∑ i, r i * Y i n ω
  have hv (n : ℕ) : IsIntegral (combined B r.ofLp) (α n) (N n) (P n) (V n) :=
    integral_linear B r.ofLp (hN n) (ha n) (X:=fun i => X i n) (fun i => hX i n)
  have hm (n : ℕ) : Measurable (U n) :=
    Finset.measurable_fun_sum _ fun i _ => (hY i n).const_mul _
  have hui (n : ℕ) : Integrable (U n) (P n) :=
    integrable_finsetSum _ fun i _ => (hi i n).const_mul _
  have hlim := gaussian_limit (combined B r.ofLp) hN ha h₂ h hv
  have hdist : TendstoInDistribution U atTop id P
      (gaussianReal 0 (combined B r.ofLp).variance) := by
    refine transfer_gaussian (b:=fun _ => 0) (fun n => (hv n).meas) hm ?_ hlim
      tendsto_const_nhds ?_
    · intro n
      simp only [add_zero]
      exact (hui n).sub (hv n).int
    · simp only [add_zero]
      exact projection_l1 r.ofLp (fun i n => (hi i n).sub (hX i n).int) he
  have hp := hdist.tendsto_charFun 1
  rw [Measure.map_id] at hp
  rw [Measure.map_id,gaussian_vector_char]
  exact hp.congr fun n => (vector_char (fun i => hY i n) r).symm

/-- Joint convergence of the normalized noise on a finite family of
deterministic signed tests, including singular Gram matrices. -/
theorem noise_limit (B : ι → Test d)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
    (hX : ∀ i n, IsIntegral (B i) (α n) (N n) (P n) (X i n)) :
    TendstoInDistribution (fun n => vector (fun i => X i n))
      atTop id P (multivariateGaussian 0 (gram B)) :=
  joint_of_comparison B hN ha hb h hX (fun i n => (hX i n).meas)
    (fun i n => (hX i n).int) (fun i => by simp)

end Limits

end Joint
end NonlinearEW
