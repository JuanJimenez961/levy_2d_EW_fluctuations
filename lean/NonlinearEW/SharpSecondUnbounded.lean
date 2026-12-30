import NonlinearEW.SharpSecondDual

/-!
# Add-one duality against unbounded configuration observables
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

private def clamp (k : ℕ) (x : ℝ) := max (min x k) (-(k:ℝ))

private lemma clamp_meas (k : ℕ) : Measurable (clamp k) := by unfold clamp; fun_prop

private lemma clamp_lip (k : ℕ) (x y : ℝ) :
    |clamp k x - clamp k y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

private lemma clamp_abs (k : ℕ) (x : ℝ) : |clamp k x| ≤ |x| := by
  have h := clamp_lip k x 0
  simpa [clamp] using h

private lemma clamp_bound (k : ℕ) (x : ℝ) : |clamp k x| ≤ (k:ℝ) :=
  abs_le.mpr ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])⟩

private lemma clamp_limit (x : ℝ) : Tendsto (fun k => clamp k x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with k hk
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  rw [clamp,min_eq_left hu,max_eq_left hl]

variable {G : Z → Env → ℝ} {H : Env → ℝ} {V : Z → Ω → ℝ}

omit [IsSFiniteKernel N] in
lemma First.joint (hG : First N P α G) :
    Integrable (fun v : Z × Ω => G v.1 (N v.2)) ((intensity 2 α).prod P) := by
  have hm : Measurable (fun v : Z × Ω => G v.1 (N v.2)) := measurable_comp_kernel hG.meas
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ v, ‖G v.1 (N v.2)‖ₑ ∂(intensity 2 α).prod P) < ∞
  rw [lintegral_prod_symm _ hm.eNorm.aemeasurable]
  exact hG.finite.lt_top

/-- Pass from bounded duality to arbitrary observables for which the two
products in the formula are absolutely integrable. The insertion law need
only hold for almost every pair. -/
theorem First.shift (hG : First N P α G) (hN : SatisfiesMecke N P (intensity 2 α))
    (hm : Measurable fun ω => H (N ω))
    (hm' : Measurable fun v : Z × Ω => H (N v.2 + Measure.dirac v.1))
    (hv : Measurable (uncurry V))
    (he : ∀ᵐ z ∂intensity 2 α, ∀ᵐ ω ∂P, H (N ω + Measure.dirac z) - H (N ω) = V z ω)
    (hi : Integrable (fun ω => compInt G (intensity 2 α) (N ω) * H (N ω)) P)
    (hi' : Integrable (fun v : Z × Ω => G v.1 (N v.2) * V v.1 v.2) ((intensity 2 α).prod P)) :
    (∫ ω, compInt G (intensity 2 α) (N ω) * H (N ω) ∂P) =
      ∫ z, ∫ ω, G z (N ω) * V z ω ∂P ∂intensity 2 α := by
  let A := fun k ω => compInt G (intensity 2 α) (N ω) * clamp k (H (N ω))
  let B := fun k (v : Z × Ω) => G v.1 (N v.2) *
    (clamp k (H (N v.2 + Measure.dirac v.1)) - clamp k (H (N v.2)))
  have hA (k) : Measurable (A k) :=
    (measurable_compInt_kernel N hG.meas).mul ((clamp_meas k).comp hm)
  have hB (k) : Measurable (B k) :=
    (measurable_comp_kernel hG.meas).mul (((clamp_meas k).comp hm').sub
      ((clamp_meas k).comp (hm.comp measurable_snd)))
  have hev : ∀ᵐ v : Z × Ω ∂(intensity 2 α).prod P,
      H (N v.2 + Measure.dirac v.1) - H (N v.2) = V v.1 v.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm'.sub (hm.comp measurable_snd)) hv)).mpr he
  have hdom (k) : ∀ᵐ v : Z × Ω ∂(intensity 2 α).prod P,
      ‖B k v‖ ≤ |G v.1 (N v.2) * V v.1 v.2| := by
    filter_upwards [hev] with v h
    unfold B
    rw [Real.norm_eq_abs,abs_mul,abs_mul,← h]
    exact mul_le_mul_of_nonneg_left (clamp_lip _ _ _) (abs_nonneg _)
  have ha : Tendsto (fun k => ∫ ω, A k ω ∂P) atTop
      (𝓝 (∫ ω, compInt G (intensity 2 α) (N ω) * H (N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => (hA k).aestronglyMeasurable)
      hi.abs ?_ (ae_of_all _ fun ω => tendsto_const_nhds.mul (clamp_limit _))
    intro k
    filter_upwards with ω
    unfold A
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (clamp_abs k _) (abs_nonneg _)
  have hb : Tendsto (fun k => ∫ v, B k v ∂(intensity 2 α).prod P) atTop
      (𝓝 (∫ v, G v.1 (N v.2) * V v.1 v.2 ∂(intensity 2 α).prod P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => (hB k).aestronglyMeasurable)
      hi'.abs hdom ?_
    filter_upwards [hev] with v h
    rw [← h]
    exact tendsto_const_nhds.mul ((clamp_limit _).sub (clamp_limit _))
  rw [← integral_prod _ hi']
  refine tendsto_nhds_unique (ha.congr fun k => ?_) hb
  rw [integral_prod _ (hi'.abs.mono' (hB k).aestronglyMeasurable (hdom k))]
  exact compInt_mul_observable hN hG.meas hG.pred hG.finite (fun n => clamp k (H n))
    ((clamp_meas k).comp hm) ((clamp_meas k).comp hm') (fun _ => clamp_bound _ _)

end NonlinearEW.Sharp
