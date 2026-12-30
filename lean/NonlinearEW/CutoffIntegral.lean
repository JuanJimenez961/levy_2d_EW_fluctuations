import NonlinearEW.CutoffContraction
import NonlinearEW.MeckeMoment

/-!
# Identification with the completed compensated integral

The mark restriction and the amplitude restriction retain either the
original integrand or zero. Their pointwise difference is eventually zero,
and its p-th power is dominated by the original energy. The comparison
therefore also works when the integrand has infinite first moment.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff
open StablePAM.CompensatedCompletion
variable {F : Input} {r : ℝ}

private lemma link_max (β b c L : ℝ) (q : SpaceTime 2) (F : Input)
    (z : Atom (Space 2)) (n : Env) :
    fieldLink (weight β (max b c) L) 0 q F z n =
      if c < z.2.2 then fieldLink (weight β b L) 0 q F z n else 0 := by
  by_cases h : c < z.2.2
  · have hw : weight β (max b c) L z.2.2 = weight β b L z.2.2 := by
      simp only [weight,indicator,mem_Ioc,max_lt_iff,h,and_true]
    simp only [fieldLink,link,hw,h,ite_true]
  · have hw : weight β (max b c) L z.2.2 = 0 := by
      simp [weight,indicator,max_lt_iff,h]
    simp [fieldLink,link,hw,h]

private lemma link_eventually (hb : 0 ≤ b) (β L : ℝ) (q : SpaceTime 2) (F : Input)
    (z : Atom (Space 2)) (n : Env) :
    ∀ᶠ k in atTop, fieldLink (weight β (max b (level L k)) L) 0 q F z n =
      retained (fieldLink (weight β b L) 0 q F) k z n := by
  let G := fieldLink (weight β b L) 0 q F
  by_cases h : G z n = 0
  · refine Eventually.of_forall fun k => ?_
    rw [link_max]
    change (if _ then G z n else 0) = retained G k z n
    simp [retained,highPart,h]
  have hz : 0 < z.2.2 := by
    by_contra! ht
    have hw : weight β b L z.2.2 = 0 := indicator_of_notMem
      (fun e : z.2.2 ∈ Ioc b L => (not_lt.mpr (ht.trans hb)) e.1) _
    exact h (by simp [G,fieldLink,link,hw])
  filter_upwards [(level_zero L).eventually_lt_const hz,
    tendsto_invLevel.eventually_lt_const (abs_pos.mpr h)] with k hk hk'
  rw [link_max,ite_eq_left hk]
  exact (ite_eq_right (not_le.mpr hk') : (if |G z n| ≤ invLevel k then 0 else G z n) = G z n).symm

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
private lemma mark_amplitude (hb : 0 ≤ b) (hp : 0 < p) (hF : Causal F) (q : SpaceTime 2)
    (he : (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β b L) 0 q F z (N ω)‖ₑ^p ∂intensity 2 α ∂P) ≠ ∞) :
    let J := fun c => fieldLink (weight β c L) 0 q F
    Tendsto (fun k => ∫⁻ ω, ∫⁻ z,
      ‖J (max b (level L k)) z (N ω) - retained (J b) k z (N ω)‖ₑ^p ∂intensity 2 α ∂P)
      atTop (𝓝 0) := by
  let J := fun c => fieldLink (weight β c L) 0 q F
  let B := fun u : Ω × Atom (Space 2) => ‖J b u.2 (N u.1)‖ₑ^p
  let D := fun k (u : Ω × Atom (Space 2)) =>
    ‖J (max b (level L k)) u.2 (N u.1) - retained (J b) k u.2 (N u.1)‖ₑ^p
  have hm (c : ℝ) : Measurable (uncurry (J c)) :=
    measurable_fieldLink (measurable_weight β c L) 0 q hF.meas
  have hB : Measurable B := ((measurable_comp_kernel (hm b)).comp measurable_swap).eNorm.pow_const _
  have hD (k : ℕ) : Measurable (D k) :=
    (((measurable_comp_kernel (hm (max b (level L k)))).comp measurable_swap).sub
      ((measurable_comp_kernel (measurable_highPart (hm b) (invLevel k))).comp measurable_swap)).eNorm.pow_const _
  have hi : (∫⁻ u, B u ∂P.prod (intensity 2 α)) ≠ ∞ := by
    rw [lintegral_prod _ hB.aemeasurable]
    exact he
  have hd (k : ℕ) : D k ≤ᵐ[P.prod (intensity 2 α)] B := by
    apply ae_of_all
    intro u
    dsimp only [D,B]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    dsimp only [J,retained,highPart]
    rw [link_max]
    split_ifs <;> simp
  have hl : ∀ᵐ u ∂P.prod (intensity 2 α), Tendsto (fun k => D k u) atTop (𝓝 0) := by
    apply ae_of_all
    intro u
    apply tendsto_const_nhds.congr'
    filter_upwards [link_eventually hb β L q F u.2 (N u.1)] with k hk
    simp only [D,J,hk,sub_self,eNorm_zero,ENNReal.zero_rpow_of_pos hp]
  have h := tendsto_lintegral_of_dominated_convergence (f:=fun _ => 0) B hD hd hi hl
  rw [lintegral_zero] at h
  refine h.congr fun k => ?_
  rw [lintegral_prod _ (hD k).aemeasurable]

/-- The compensated integral evaluated on finite mark bands has the same
Lᵖ limit as the bounded, finite-intensity completion. -/
theorem raw_lp (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (ht : q.1 ≤ T) {I : Ω → ℝ}
    (hI : IsCompensatedLpIntegral N P (intensity 2 α) p (fieldLink (weight β b L) 0 q F) I) :
    Tendsto (fun k => eLpNorm
      (sample N (rawK α β (max b (level L k)) L F) q - I) (ENNReal.ofReal p) P)
      atTop (𝓝 0) := by
  have hp1 := hα.trans hp
  have hp0 := zero_lt_one.trans hp1
  let M := meckeOn_of_satisfiesMecke hN univ
  let J := fun c => fieldLink (weight β c L) 0 q F
  have hm (c : ℝ) : Measurable (uncurry (J c)) :=
    measurable_fieldLink (measurable_weight β c L) 0 q hF.meas
  have hi := energy_finite (L:=L) hα hβ hb hp hp2 hr hT hF hf q ht
  have h := (ENNReal.Tendsto.const_mul (a:=(4:ℝ≥0∞))
    (mark_amplitude hb hp0 hF q hi) (Or.inr ENNReal.ofNat_ne_top)).ennrpow_const (1/p)
  rw [mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at h
  have hlim := h.add (retained_lp M (hm b) (hF.pred _ _ _ _) hi hp1 hp2 hI)
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro k
  let c := max b (level L k)
  let A := fun ω => compInt (J c) (intensity 2 α) (N ω)
  let B := fun ω => compInt (retained (J b) k) (intensity 2 α) (N ω)
  have hA : Measurable A := measurable_compInt_kernel _ (hm c)
  have hB : Measurable B := measurable_compInt_kernel _ (measurable_highPart (hm b) _)
  change eLpNorm (sample N (rawK α β c L F) q - I) _ _ ≤ _
  rw [eLpNorm_congr_ae ((raw_eq (β:=β) (b:=c) (L:=L) (F:=F) hN q).sub
    (EventuallyEq.rfl (f:=I)))]
  change eLpNorm (A-I) _ _ ≤ _
  rw [show A-I = (A-B)+(B-I) by abel]
  refine (eLpNorm_add_le (one_le hp1)).trans (add_le_add ?_ le_rfl)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top (hA.sub hB).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hc : 0 < c := lt_max_of_lt_right (level_pos hL k)
  have hcL : c ≤ L := max_le hbL (level_le hL.le k)
  exact ENNReal.rpow_le_rpow
    (compInt_diff_bound M (hm c) (hF.pred _ _ _ _)
      (first_finite hα hβ hc hcL hp1 hr hT hF hf q ht)
      (measurable_highPart (hm b) _) (isPredictableFun_highPart (hF.pred _ _ _ _) _)
      (retained_finite hp1 hi k) hp1 hp2) (one_div_pos.mpr hp0).le

/-- The actual jointly measurable output, including b=0, realizes the
completed compensated Lᵖ integral at each deterministic point. -/
theorem K_integral (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p r T F ≠ ∞)
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    IsCompensatedLpIntegral N P (intensity 2 α) p (fieldLink (weight β b L) 0 q F)
      (sample N (K α β b L F) q) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  obtain ⟨J,hJ,_⟩ := exists_moment_bound (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink (measurable_weight β b L) 0 q hF.meas) (hF.pred q β b L)
    (hα.trans hp) hp2 (energy_finite hα hβ hb hp hp2 hr hT hF hf q ht)
  have h := raw_lp hN hα hβ hL hb hbL hp hp2 hr hT hF hf q ht hJ
  have he : J =ᵐ[P] sample N (K α β b L F) q :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top h)
      (tendstoInMeasure_of_tendsto_ae (fun _ => (hF.raw.sample_meas q).aestronglyMeasurable)
        (K_ae hN hα hβ hL hb hbL hp hp2 hr hT hF hf q hq ht))
  refine ⟨hJ.memLp.ae_eq he, hJ.converges.congr fun k => ?_⟩
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub he)

end Cutoff
end NonlinearEW.White
