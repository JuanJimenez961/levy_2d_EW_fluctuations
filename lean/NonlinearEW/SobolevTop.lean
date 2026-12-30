import NonlinearEW.SobolevMild
import NonlinearEW.HilbertTopProjection

/-!
# Exact spatial versions without smallness at finite lower cutoff

A spatial L¹ density always has a coarse Sobolev version. We compare it on
all real test functions with the last-jump Hilbert representation. This
improves the index from -2 to any negative number.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White
open NonlinearEW.Hilbert

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β T e r ℓ : ℝ}
  {φ : Cutoff Space2}
  {u : Ω → Space 2 → ℝ}

omit [IsProbabilityMeasure P] in
lemma version_of_ae (hu : Measurable (uncurry u))
    (h : ∀ᵐ ω ∂P, ∃ v : H^{-r}(Space2), Represents (spatial φ (u ω)) v) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ u X := by
  classical
  let B := {ω | ¬∃ v : H^{-r}(Space2), Represents (spatial φ (u ω)) v}
  let S := (toMeasurable P B)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable P B).compl
  have ha : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff]
    change P Sᶜ = 0
    rw [show Sᶜ = toMeasurable P B by simp [S],measure_toMeasurable]
    exact ae_iff.mp h
  let F := fun ω x => if ω ∈ S then spatial φ (u ω) x else 0
  have hm : Measurable (uncurry F) :=
    Measurable.ite (hS.preimage measurable_fst) (measurable_spatial φ hu) measurable_const
  have hx (ω) : ∃ v : H^{-r}(Space2), Represents (F ω) v := by
    by_cases hω : ω ∈ S
    · have hg : ω ∉ B := fun h' => hω (subset_toMeasurable P B h')
      simpa [F,hω] using not_not.mp hg
    · exact ⟨0,by simpa [F,hω] using (Represents.zero (E:=Space2) (-r))⟩
  choose X hX using hx
  refine ⟨X,Represents.measurable hm hX,?_⟩
  filter_upwards [ha] with ω hω
  simpa [F,hω] using hX ω

omit [IsProbabilityMeasure P] in
lemma version_coarse (hu : Measurable (uncurry u))
    (hi : ∀ᵐ ω ∂P, Integrable (spatial φ (u ω))) :
    ∃ X : Ω → H^{-(2:ℝ)}(Space2), Version P φ u X := by
  apply version_of_ae hu
  filter_upwards [hi] with ω hω
  let f := spatial φ (u ω)
  have hm := (continuous_weighted hω 2).aestronglyMeasurable (μ:=volume)
  have h : MemLp (weighted 2 f) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hd : (Module.finrank ℝ Space2 : ℝ) < 2*2 := by norm_num [Space2]
    refine ((weight_int hd).mul_const ((∫ x, ‖f x‖)^2)).mono_nonneg (hm.norm.pow 2)
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun z => ?_)
    rw [weighted_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (Real.norm_fourier_le_integral_norm f z) 2) (by positivity)
  exact ⟨_,represents_of_weighted hω h⟩

omit [IsProbabilityMeasure P] in
lemma version_of_projection {X : Ω → H^{-r}(Space2)} (hm : Measurable X)
    (hu : Measurable (uncurry u)) (hi : ∀ᵐ ω ∂P, Integrable (spatial φ (u ω)))
    (h : ∀ ψ, ∀ᵐ ω ∂P, ∫ x, spatialTest φ ψ x * u ω x = realTest (-r) ψ (X ω)) :
    Version P φ u X := by
  obtain ⟨Y,hY⟩ := version_coarse hu hi
  have he := ae_all_closed (μ:=P) (hm.prodMk hY.meas)
    (Q:=fun ψ v => realTest (-r) ψ v.1 = realTest (-2) ψ v.2)
    (fun ψ => isClosed_eq ((realTest _ ψ).continuous.comp continuous_fst)
      ((realTest _ ψ).continuous.comp continuous_snd)) (fun ψ => by
        filter_upwards [h ψ,hY.rep] with ω hw hy
        exact hw.symm.trans (eval_spatial hy ψ).symm)
  refine ⟨hm,?_⟩
  filter_upwards [he,hY.rep] with ω hω hy
  refine ⟨hy.int,fun ψ => ?_⟩
  rw [← hy.eval]
  apply Complex.ext
  · exact hω ψ
  · have hh := hω (Complex.I • ψ)
    simpa only [realTest_apply,test_apply,map_smul,smul_eq_mul,Complex.I_mul_re,neg_inj] using hh

lemma spatial_int (φ : Cutoff Space2) (hu : Measurable (uncurry u))
    {B : ℝ≥0∞} (hB : B < ∞) (hb : ∀ x, (∫⁻ ω, ‖u ω x‖ₑ ∂P) ≤ B) :
    ∀ᵐ ω ∂P, Integrable (spatial φ (u ω)) := by
  have hi := mass_le φ hu zero_le_one (P:=P) (fun x => by simpa using hb x)
  have hh := hi.trans_lt (ENNReal.mul_lt_top (windowMass_lt_top φ zero_lt_one) hB)
  filter_upwards [ae_lt_top (measurable_mass φ hu 1) hh.ne] with ω hw
  have hm : Measurable (spatial φ (u ω)) :=
    (measurable_spatial φ hu).comp (measurable_const.prodMk measurable_id)
  exact ⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
    (by simpa only [ENNReal.rpow_one] using hw)⟩

lemma step_first (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hβ : 0 ≤ β)
    (ht : 0 < T) (k : ℕ) (x : Space 2) :
    (∫⁻ ω, ‖stepField N α β T k ω x‖ₑ ∂P) ≤ 2 := by
  have hi : (∫⁻ ω, ‖Profile.flat.step N α β (T,x) k ω‖ₑ ∂P) ≤ 1 := by
    refine (lintegral_mono ?_).trans (top_mean Profile.flat hN ha hβ (invLevel_pos k)
      (T,x) ht.le).le
    intro ω
    dsimp only [Profile.step]
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine (lintegral_mono fun _ => eNorm_sub_le).trans ?_
  rw [lintegral_add_right _ measurable_const]
  exact (add_le_add hi le_rfl).trans (by norm_num)

lemma step_version (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hβ : 0 ≤ β)
    (ht : 0 < T) (hr : 0 < r) (φ : Cutoff Space2) (k : ℕ) :
    Version P φ (stepField N α β T k) ((heatInput hr φ ht).last N α β (invLevel k) T
      (measurable_weightTop β (invLevel k))) := by
  let F := heatInput hr φ ht
  refine version_of_projection (F.last_meas _ _ _ _ _) (stepField_meas k)
    (spatial_int φ (stepField_meas k) (by norm_num : (2:ℝ≥0∞)<∞)
      (step_first hN ha hβ ht k)) fun ψ => ?_
  exact F.top_projection (realTest (-r) ψ) (eval_heat hr ht φ ψ) hN ha hβ (invLevel_pos k)
    ht (spatialTest_meas φ ψ) (spatialTest_int φ ψ) (spatialTest_bound φ ψ)

end Planar
end NonlinearEW.Sobolev
