import NonlinearEW.UniformPoisson
import NonlinearEW.LevyMoment
import StablePAM.Noise.CompensatedCompletion

/-!
# The same constant in the Mecke completion

StablePAM truncates the integration domain and large values. LevyIntegration
retains values above a vanishing threshold. Here both approximations have
the same limit in Lᵖ. At this stage `G` is a configuration integrand.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open StablePAM.CompensatedCompletion
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ]
    {G H : Atom X → Measure (Atom X) → ℝ} {p : ℝ}

abbrev retained (G : Atom X → Measure (Atom X) → ℝ) (n : ℕ) :=
  highPart G (1 / ((n:ℝ)+1))

theorem retained_eq (G : Atom X → Measure (Atom X) → ℝ) (n : ℕ) (z m) :
    retained G n z m = LevyIntegration.above n (G z m) := by
  simp only [retained,highPart,LevyIntegration.above,← not_le,ite_not]

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] [SigmaFinite μ] in
theorem retained_finite (hp : 1 < p)
    (hg : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P) ≠ ∞) (n : ℕ) :
    (∫⁻ ω, ∫⁻ z, ‖retained G n z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ := by
  have hc : ((n:ℝ≥0∞)+1)^p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans hp).le (by simp)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hg) ?_
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro z
  dsimp only
  rw [retained_eq]
  exact LevyIntegration.retain_first_le hp.le n _

theorem compInt_diff_bound (hM : MeckeOn univ N P μ)
    (hm : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂μ ∂P) ≠ ∞)
    (hn : Measurable (uncurry H)) (hq : IsPredictableFun H)
    (hj : (∫⁻ ω, ∫⁻ z, ‖H z (N ω)‖ₑ ∂μ ∂P) ≠ ∞)
    (h₁ : 1 < p) (h₂ : p < 2) :
    (∫⁻ ω, ‖compInt G μ (N ω) - compInt H μ (N ω)‖ₑ ^ p ∂P) ≤
      4 * ∫⁻ ω, ∫⁻ z, ‖G z (N ω) - H z (N ω)‖ₑ ^ p ∂μ ∂P := by
  let D := fun z m => G z m - H z m
  have hD : Measurable (uncurry D) := hm.sub hn
  have hd : IsPredictableFun D := by
    intro z v m hv
    dsimp [D]
    rw [hp z v m hv,hq z v m hv]
  have hf : (∫⁻ ω, ∫⁻ z, ‖D z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hi,hj⟩) ?_
    have ha : Measurable (fun r : Ω × Atom X => ‖G r.2 (N r.1)‖ₑ) :=
      ((measurable_comp_kernel hm).comp measurable_swap).eNorm
    rw [← lintegral_add_left (ha.lintegral_prod_right' (ν:=μ))]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← lintegral_add_left (show Measurable (fun z => ‖G z (N ω)‖ₑ) from
      ha.comp (measurable_const.prodMk measurable_id))]
    exact lintegral_mono fun _ => eNorm_sub_le
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (compInt_uniform hM hD hd hf h₁ h₂)
  filter_upwards [ae_integrable_of_mecke hM hm (by simp) hp hi,
    ae_integrable_of_mecke hM hn (by simp) hq hj] with ω hx hy
  unfold D
  rw [compInt_sub (G₁:=G) (G₂:=H) hx.1 hy.1 hx.2 hy.2]

omit [IsSFiniteKernel N] in
private theorem trunc_info (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (n : ℕ) :
    Measurable (uncurry (truncation μ G n)) ∧ IsPredictableFun (truncation μ G n) ∧
    (∫⁻ ω, ∫⁻ z, ‖truncation μ G n z (N ω)‖ₑ ∂μ ∂P) ≠ ∞ := by
  refine ⟨Measurable.ite (((measurableSet_spanningSets μ n).preimage measurable_fst).inter
    (measurableSet_le (continuous_abs.measurable.comp hG) measurable_const)) hG measurable_const,
    ?_, ?_⟩
  · intro z x m ht
    unfold truncation
    rw [hp z x m ht]
  · let c := ENNReal.ofReal (n:ℝ)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show c ≠ ∞ from ENNReal.ofReal_ne_top)
      (measure_spanningSets_lt_top μ n).ne) ?_
    calc
      _ ≤ ∫⁻ _ : Ω, c * μ (spanningSets μ n) ∂P := by
        apply lintegral_mono
        intro ω
        rw [← lintegral_indicator_const (measurableSet_spanningSets μ n)]
        apply lintegral_mono
        intro z
        dsimp only [truncation]
        split_ifs with h
        · rw [indicator_of_mem h.1,Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal h.2
        · rw [eNorm_zero]; exact zero_le
      _ = _ := by simp

set_option maxHeartbeats 700000 in
omit [IsSFiniteKernel N] in
private theorem approx_error (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (h₁ : 1 < p) (hg : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P) ≠ ∞) :
    Tendsto (fun n => ∫⁻ ω, ∫⁻ z, ‖retained G n z (N ω) -
      truncation μ G n z (N ω)‖ₑ ^ p ∂μ ∂P) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans h₁
  let F := fun n (r : Ω × Atom X) => ‖retained G n r.2 (N r.1) -
    truncation μ G n r.2 (N r.1)‖ₑ ^ p
  let B := fun r : Ω × Atom X => ‖G r.2 (N r.1)‖ₑ ^ p
  have hB : Measurable B := ((measurable_comp_kernel hG).comp measurable_swap).eNorm.pow_const _
  have hF (n : ℕ) : Measurable (F n) := by
    have ht := (trunc_info (μ:=μ) (P:=P) (N:=N) hG hp n).1
    exact (((measurable_comp_kernel (N:=N) (measurable_highPart hG (1/((n:ℝ)+1)))).comp measurable_swap).sub
      ((measurable_comp_kernel (N:=N) ht).comp measurable_swap)).eNorm.pow_const _
  have hb (n : ℕ) : F n ≤ᵐ[P.prod μ] B := by
    apply ae_of_all
    intro r
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    dsimp [retained,highPart,truncation]
    split_ifs <;> simp
  have hf : (∫⁻ z, B z ∂P.prod μ) ≠ ∞ := by
    rw [lintegral_prod _ hB.aemeasurable]
    exact hg
  have hl : ∀ᵐ r ∂P.prod μ, Tendsto (fun n => F n r) atTop (𝓝 0) := by
    apply ae_of_all
    rintro ⟨ω,z⟩
    obtain ⟨k,hk⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets μ) z
    obtain ⟨l,hl⟩ := exists_nat_ge |G z (N ω)|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l,
      LevyIntegration.eventually_above (G z (N ω))] with n hn hn' he
    have hz := monotone_spanningSets μ hn hk
    have hx : |G z (N ω)| ≤ n := hl.trans (by exact_mod_cast hn')
    simp only [F,retained_eq,he,truncation,hz,hx,and_self,↓reduceIte,
      sub_self,eNorm_zero,ENNReal.zero_rpow_of_pos hp0]
  have ht := tendsto_lintegral_of_dominated_convergence (f:=fun _ => 0) B hF hb hf hl
  rw [lintegral_zero] at ht
  exact ht.congr fun n => lintegral_prod (μ:=P) (ν:=μ) (F n) (hF n).aemeasurable

/-- The absolute-amplitude cutoff converges in the same Lᵖ space as the
bounded, finite-intensity cutoff used to define the StablePAM integral. -/
theorem retained_lp (hM : MeckeOn univ N P μ)
    (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hg : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P) ≠ ∞)
    (h₁ : 1 < p) (h₂ : p < 2) {J : Ω → ℝ}
    (hJ : IsCompensatedLpIntegral N P μ p G J) :
    Tendsto (fun n => eLpNorm ((fun ω => compInt (retained G n) μ (N ω)) - J)
      (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans h₁
  have ht := ENNReal.Tendsto.const_mul (a:=(4:ℝ≥0∞)) (approx_error hG hp h₁ hg)
    (Or.inr ENNReal.ofNat_ne_top)
  have hl := (ENNReal.continuous_rpow_const (y:=1/p)).continuousAt.tendsto.comp ht
  simp only [comp_def, mul_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at hl
  have hlim := hl.add hJ.converges
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  obtain ⟨hm,ht',hi⟩ := trunc_info (N:=N) (P:=P) (μ:=μ) hG hp n
  let A := fun ω => compInt (retained G n) μ (N ω)
  let B := fun ω => compInt (truncation μ G n) μ (N ω)
  have hA : Measurable A := measurable_compInt_kernel _ (measurable_highPart hG _)
  have hB : Measurable B := measurable_compInt_kernel _ hm
  have h1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal h₁.le
  change eLpNorm (A-J) _ _ ≤ _
  rw [show A-J = (A-B)+(B-J) by abel]
  refine (eLpNorm_add_le h1).trans (add_le_add ?_ le_rfl)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top (hA.sub hB).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_le_rpow (compInt_diff_bound hM (measurable_highPart hG _)
    (isPredictableFun_highPart hp _) (retained_finite h₁ hg n) hm ht' hi h₁ h₂)
    (one_div_pos.mpr hp0).le

theorem compInt_power_four (hM : MeckeOn univ N P μ)
    (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hg : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ^ p ∂μ ∂P) ≠ ∞)
    (h₁ : 1 < p) (h₂ : p < 2) :
    ∃ I : Ω → ℝ, Measurable I ∧
      TendstoInMeasure P (fun (j : ℕ) ω => compInt (highPart G (1 / ((j:ℝ) + 1))) μ (N ω)) atTop I ∧
      (∫⁻ ω, ‖I ω‖ₑ ^ p ∂P) ≤ 4 * ∫⁻ ω, ∫⁻ u, ‖G u (N ω)‖ₑ ^ p ∂μ ∂P := by
  obtain ⟨J,hJ,_⟩ := exists_moment_bound hM hG hp h₁ h₂ hg
  let I := hJ.memLp.aestronglyMeasurable.mk J
  have he : J =ᵐ[P] I := hJ.memLp.aestronglyMeasurable.ae_eq_mk
  have hp0 := zero_lt_one.trans h₁
  have ht : TendstoInMeasure P (fun j ω => compInt (retained G j) μ (N ω)) atTop I :=
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (retained_lp hM hG hp hg h₁ h₂ hJ)).congr
        (fun _ => EventuallyEq.rfl) he
  refine ⟨I,hJ.memLp.aestronglyMeasurable.measurable_mk,ht,?_⟩
  obtain ⟨φ,_,hl⟩ := ht.exists_seq_tendsto_ae
  let Y := fun n ω => ‖compInt (retained G (φ n)) μ (N ω)‖ₑ^p
  have hm (n : ℕ) : Measurable (Y n) :=
    (measurable_compInt_kernel N (measurable_highPart hG _)).eNorm.pow_const _
  calc
    _ = ∫⁻ ω, liminf (fun n => Y n ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hl] with ω hω using (hω.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, Y n ω ∂P) atTop := lintegral_liminf_le hm
    _ ≤ _ := by
      refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      apply Eventually.of_forall
      intro n
      refine (compInt_uniform hM (measurable_highPart hG _) (isPredictableFun_highPart hp _)
        (retained_finite h₁ hg (φ n)) h₁ h₂).trans
          (mul_le_mul' le_rfl (lintegral_mono fun _ => lintegral_mono fun _ => ?_))
      apply ENNReal.rpow_le_rpow _ hp0.le
      unfold highPart; split_ifs <;> simp

end NonlinearEW
