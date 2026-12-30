import NonlinearEW.SobolevFatou
import NonlinearEW.HilbertVoidBound
import NonlinearEW.SobolevEnvelope

/-!
# Fixed-time regularity for every subcritical planar stable index

For any 1 < α < 2 and nonnegative coupling the flat field has measurable
versions in every negative Sobolev space after smooth compact localization.
No smallness of the coupling is imposed. The spatial void events exhaust
the probability space, and the sole higher exponent needed in each event
comes from the original StablePAM moment theorem.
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
  (hN : SatisfiesMecke N P (intensity 2 α))
  (ha : 1 < α) (h₂ : α < 2) (hβ : 0 ≤ β)
include hN ha h₂ hβ

lemma field_first (ht : 0 < T) (x : Space 2) :
    (∫⁻ ω, ‖field N α β T ω x‖ₑ ∂P) ≤ 2 := by
  have h : (∫⁻ ω, ‖Profile.flat.full N α β (T,x) ω‖ₑ ∂P) = 1 :=
    Profile.flat.full_enorm hN ha h₂ hβ ht.le
  refine (lintegral_mono fun _ => eNorm_sub_le).trans ?_
  rw [lintegral_add_right _ measurable_const,h]
  norm_num

lemma density_limit (ht : 0 < T) (φ : Cutoff Space2) :
    Tendsto (fun k => mass P φ
      (fun ω x => stepField N α β T k ω x - field N α β T ω x) 1) atTop (𝓝 0) := by
  let D := fun k ω x => stepField N α β T k ω x - field N α β T ω x
  have hm (k) : Measurable (uncurry (D k)) := (stepField_meas k).sub field_meas
  have hm' (k) : Measurable (fun x : Space2 => ∫⁻ ω, ‖D k ω x.ofLp‖ₑ ∂P) :=
    (((hm k).comp (measurable_snd.prodMk
      ((WithLp.measurable_ofLp 2 (Space 2)).comp measurable_fst))).eNorm).lintegral_prod_right'
  have h' (k x) : (∫⁻ ω, ‖D k ω x‖ₑ ∂P) ≤ 2 := by
    have h₀ := Profile.flat.step_error_le (q:=(T,x)) hN ha h₂ hβ ht.le k
    simp only [D,field,stepField,sub_sub_sub_cancel_right]
    exact h₀.trans (by norm_num [Profile.flat])
  have ht' (x) : Tendsto (fun k => ∫⁻ ω, ‖D k ω x‖ₑ ∂P) atTop (𝓝 0) := by
    simpa only [D,field,stepField,sub_sub_sub_cancel_right] using Profile.flat.full_l1
      (q:=(T,x)) hN ha h₂ hβ ht.le
  have hφ := φ.smooth.continuous.measurable.eNorm
  have hφ' := windowMass_lt_top φ zero_lt_one
  simp only [windowMass,ENNReal.rpow_one] at hφ'
  change Tendsto (fun k => mass P φ (D k) 1) _ _
  simp_rw [fun k => mass_eq (P:=P) φ (hm k) zero_le_one,ENNReal.rpow_one]
  rw [← lintegral_zero (μ:= (volume : Measure Space2))]
  refine tendsto_lintegral_of_dominated_convergence (fun x => ‖φ.val x‖ₑ * 2)
    (fun k => hφ.mul (hm' k)) (fun k => ae_of_all _ fun x => mul_le_mul_right (h' k _) _)
    ?_ (ae_of_all _ fun x => ?_)
  · rw [lintegral_mul_const _ hφ]
    exact ENNReal.mul_ne_top hφ'.ne (by norm_num)
  · have h := ENNReal.Tendsto.const_mul (a:=‖φ.val x‖ₑ) (ht' x.ofLp) (Or.inr eNorm_ne_top)
    rwa [mul_zero] at h

lemma step_liminf (hr : 0 < r) (ht : 0 < T) (φ : Cutoff Space2) (n : ℕ → ℕ) :
    ∀ᵐ ω ∂P, liminf (fun k => ‖(heatInput hr φ ht).last N α β (invLevel (n k)) T
      (measurable_weightTop β (invLevel (n k))) ω‖ₑ) atTop < ∞ := by
  let F := heatInput hr φ ht
  let X := fun k => F.last N α β (invLevel (n k)) T (measurable_weightTop β (invLevel (n k)))
  have hm (k : ℕ) : Measurable (fun ω => ‖X k ω‖ₑ) := (F.last_meas (N:=N) α β (invLevel (n k)) T (measurable_weightTop β (invLevel (n k)))).eNorm
  obtain ⟨γ,p,_,hγ,hγ',hp,hp',hp₂,hg,_⟩ :=
    exists_spatial_moment_exponents (d:=2) ha h₂ (by norm_num; linarith)
  have ht' := tendsto_prob_truncSet hN (zero_lt_one.trans ha) T (0:Space 2) hγ'
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto ht' ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  obtain ⟨B,hB,hb⟩ := F.void_bound hN ha hβ hp (hp'.trans hp₂) hγ hL
    (by simpa using hg) T (fun _ hA => heat_envelope hr φ ht (ha.trans hp).le (hp'.trans hp₂) hA)
  let S := voidEvent N (truncSet T 0 γ L)
  have hR : MeasurableSet S := voidEvent_meas (measurableSet_truncSet _ _ _ _)
  have hi := lintegral_liminf_le (μ:=P.restrict S) (u:=atTop) hm
  have hb' (k) : (∫⁻ ω in S, ‖X k ω‖ₑ ∂P) ≤ B :=
    hb _ (invLevel_pos _) ((antitone_nat_of_succ_le invLevel_anti (Nat.zero_le _)).trans
      (by simp [invLevel]))
  have ha' := ae_lt_top (Measurable.liminf hm)
    (hi.trans_lt ((liminf_le_of_frequently_le' (Frequently.of_forall hb')).trans_lt hB)).ne
  apply measure_mono_ae
  filter_upwards [(ae_restrict_iff' hR).mp ha'] with ω hω
  exact fun hf hz => hf (hω hz)

theorem field_version (hr : 0 < r) (ht : 0 < T) (φ : Cutoff Space2) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ (field N α β T) X :=
  version_fatou field_meas
    (spatial_int φ field_meas (by norm_num : (2:ℝ≥0∞)<∞) (field_first hN ha h₂ hβ ht))
    (fun k => stepField_meas k) (step_version hN ha hβ ht hr φ)
    (density_limit hN ha h₂ hβ ht φ)
    (fun n _ => step_liminf hN ha h₂ hβ hr ht φ n)

theorem mild_version (hr : 0 < r) (ht : 0 < T) (φ : Cutoff Space2) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ (mild N α β ht) X := by
  obtain ⟨X,hX⟩ := field_version hN ha h₂ hβ hr ht φ
  exact ⟨_,(mild_iff hN ha hβ ht).mpr (hX.smul _)⟩

end Planar
end NonlinearEW.Sobolev
