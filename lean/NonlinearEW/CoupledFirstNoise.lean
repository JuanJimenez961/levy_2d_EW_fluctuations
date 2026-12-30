import NonlinearEW.CoupledFirstBand

/-! # Signed stable noise as a small-jump integral plus a controlled tail -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}
open NonlinearEW.White.Cutoff (level level_le level_pos level_zero)

theorem small_limit (hN : SatisfiesMecke N P (intensity 2 α))
    (hB : supported T B) (ha : 1 < α) (hb : α < 2) (hL : 0 < L) :
    Tendsto (fun n => smallIntegral hN B T ha hb (level_pos hL n))
      atTop (𝓝 0) := by
  have ht := (level_zero L).rpow_const (p:=2-α) (Or.inr (sub_pos.mpr hb).le)
  rw [Real.zero_rpow (sub_pos.mpr hb).ne'] at ht
  have hh := ((ht.const_mul (α/(2-α))).const_mul (B.variance:ℝ)).sqrt
  rw [mul_zero,mul_zero,Real.sqrt_zero] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  exact (congrArg Real.sqrt (small_norm hN hB ha hb (level_pos hL n)).symm).trans
    (Real.sqrt_sq (norm_nonneg _))

theorem small_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (hB : supported T B) (ha : 1 < α) (hb : α < 2) (hL : 0 < L)
    (hX : IsIntegral B α N P X) :
    ⇑(noiseScale α • smallIntegral hN B T ha hb hL) =ᵐ[P] X - signedCut B α N L := by
  have ht := ((small_limit hN hB ha hb hL).const_sub
    (smallIntegral hN B T ha hb hL)).const_smul (noiseScale α)
  rw [sub_zero] at ht
  have he := (tendstoInMeasure_of_tendsto_Lp ht).congr
    (fun n => band_eq hN hB ha hb (level_pos hL n) (level_le hL.le n)) (EventuallyEq.refl ..)
  have hl : Tendsto (level L) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨level_zero _,Eventually.of_forall (level_pos hL)⟩
  apply tendstoInMeasure_ae_unique he
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  simp only [sub_sub_sub_cancel_right]
  exact hX.approx.comp hl

lemma tail_mass (B : Test 2) (ha : 1 < α) (hb : α < 2) :
    (∫ z, ‖Joint.mark B α (Stein.cutoff α) z‖ ∂intensity 2 α) =
      (∫ q, |B.val q|) * ((2-α)/(α-1)) := by
  have hh := Stein.full_high ha hb
  have hc : 0 < Stein.cutoff α := inv_pos.mpr (noiseScale_pos ha hb)
  have he (z : Z) : ‖Joint.mark B α (Stein.cutoff α) z‖ =
      Stein.product (fun q => |B.val q|) (Stein.high α) z := by
    by_cases hz : z.2.2 ∈ Ioi (Stein.cutoff α)
    · rw [Real.norm_eq_abs,Joint.mark,markAmplitude,indicator_of_mem hz,id_eq,
        abs_mul,abs_of_pos (hc.trans hz),abs_mul,abs_of_pos (noiseScale_pos ha hb),
        Stein.product,Stein.high,indicator_of_mem hz]
      ring
    · simp [Joint.mark,markAmplitude,Stein.product,Stein.high,hz]
  simp_rw [he,(Stein.separated B.int.abs hh.1).2,hh.2]

lemma tail_bound (hN : SatisfiesMecke N P (intensity 2 α)) (B : Test 2)
    (ha : 1 < α) (hb : α < 2) :
    (∫ ω, |signedCut B α N (Stein.cutoff α) ω| ∂P) ≤
      2 * ((∫ q, |B.val q|) * ((2-α)/(α-1))) := by
  have hc : 0 < Stein.cutoff α := inv_pos.mpr (noiseScale_pos ha hb)
  obtain ⟨hi,hh⟩ := Joint.one_cut B hN ha hc
  let F := Joint.mark B α (Stein.cutoff α)
  have hm : Measurable F :=
    measurable_markAmplitude (B.meas.const_mul _) measurableSet_Ioi
  have he : signedCut B α N (Stein.cutoff α) =ᵐ[P]
      fun ω => compInt (fun z _ => F z) (intensity 2 α) (N ω) :=
    hh.mono fun _ hω => hω.2
  have hd := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G:=fun z _ => F z) (hm.comp measurable_fst) (by simp) (fun _ _ _ _ => rfl)
  rw [lintegral_const,measure_univ,mul_one] at hd
  have hv := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hi.hasFiniteIntegral.ne) hd
  have hx := (Stein.cut_int B hN ha hc).congr he
  erw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,
    ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hx.aestronglyMeasurable] at hv
  rw [← tail_mass B ha hb]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
  filter_upwards [he] with ω hω
  exact (congrArg abs hω).trans (Real.norm_eq_abs _).symm

lemma l1_le_l2 (Y : Lp ℝ 2 P) : (∫ ω, |Y ω| ∂P) ≤ ‖Y‖ := by
  have hh := Lp.memLp Y
  simp_rw [← Real.norm_eq_abs]
  rw [Lp.norm_def,integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
  exact ENNReal.toReal_mono hh.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

end NonlinearEW.CoupledFirst
