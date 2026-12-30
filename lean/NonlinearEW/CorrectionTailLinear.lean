import NonlinearEW.CorrectionTailSolution

/-!
# Identification and first moment of the omitted part of the compensated linear integral
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b M : ℝ} (D : Flat.Probe)

lemma mark_difference (α : ℝ) (hab : a ≤ b) :
    q D α a b = Joint.mark D.data.o.asTest α a - Joint.mark D.data.o.asTest α b := by
  funext z
  simp only [q,Stein.product,mark,Joint.mark,markAmplitude,D.kernel,Pi.sub_apply]
  rcases le_or_gt z.2.2 a with h|h
  · simp [h.not_gt,(h.trans hab).not_gt]
  rcases le_or_gt z.2.2 b with h'|h'
  · simp [h,h',h'.not_gt]
    ring
  simp [h,h',h'.not_ge]

lemma J_eq (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (h : 0 < a) (hab : a ≤ b) :
    (fun ω => J D α a b (N ω)) =ᵐ[P]
      signedCut D.data.o.asTest α N a - signedCut D.data.o.asTest α N b := by
  obtain ⟨hi,hx⟩ := Joint.one_cut D.data.o.asTest hN ha h
  obtain ⟨hj,hy⟩ := Joint.one_cut D.data.o.asTest hN ha (h.trans_le hab)
  filter_upwards [hx,hy] with ω hω hω'
  rw [Pi.sub_apply,hω.2,hω'.2,J,mark_difference D α hab,single,compInt]
  erw [integral_sub hω.1 hω'.1,integral_sub hi hj]
  ring

theorem linear_eq {X : Ω → ℝ} (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (h : 0 < b) (hX : IsIntegral D.data.o.asTest α N P X) :
    X - linear D P N α b =ᵐ[P] signedCut D.data.o.asTest α N b := by
  let C := signedCut D.data.o.asTest α N
  have hl : Tendsto (Cutoff.level b) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Cutoff.level_zero _,Eventually.of_forall (Cutoff.level_pos h)⟩
  have hz : TendstoInMeasure P (fun n => C (Cutoff.level b n) - C b) atTop (X-C b) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    simp only [sub_sub_sub_cancel_right]
    exact hX.approx.comp hl
  have he := tendstoInMeasure_ae_unique ((linear_spec D hN ha hb h).in_measure.congr
    (fun n => J_eq D hN ha (Cutoff.level_pos h n) (Cutoff.level_le h.le n))
    (EventuallyEq.refl ..)) hz
  filter_upwards [he] with ω hω
  rw [Pi.sub_apply,hω,Pi.sub_apply,sub_sub_cancel]

lemma mark_tail (ha : 1 < α) (hb : α < 2) (hM : 1 ≤ M) :
    (∫ z, noiseScale α * (Ioi (ceiling α M)).indicator id z ∂levyMeasure α) = size α M := by
  have hc := cap_pos ha hb hM
  have he : (∫ z in Ioi (ceiling α M), z ∂levyMeasure α) =
      α/(α-1) * (ceiling α M)^(1-α) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f:=fun z : ℝ => z)
      ((ae_restrict_mem (μ:=levyMeasure α) (measurableSet_Ioi (a:=ceiling α M))).mono
        (fun z hz => (hc.trans hz).le)) measurable_id.aestronglyMeasurable,
      lintegral_levy_large_one ha hc,ENNReal.toReal_ofReal (by
        have := sub_pos.mpr ha
        positivity)]
  have hα := zero_lt_one.trans ha
  have h₁ := sub_pos.mpr ha
  have hp := Stein.inverse_power ha hb 1
  rw [Nat.cast_one,pow_one] at hp
  rw [integral_const_mul,integral_indicator measurableSet_Ioi]
  change noiseScale α * (∫ z in Ioi (ceiling α M), z ∂levyMeasure α) = _
  rw [he,ceiling,Real.mul_rpow (zero_le_one.trans hM) (cutoff_pos ha hb).le,size,
    show (2-α)/(α-1) = α / (α-1) * ((2-α)/α) by field_simp,←hp]
  ring

def linearCost := 2 * ∫ z, |D.data.o.asTest.val z|

lemma linearCost_nn : 0 ≤ linearCost D :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)

lemma mark_norm (ha : 1 < α) (hb : α < 2) (hM : 1 ≤ M) :
    2 * (∫ z, ‖Joint.mark D.data.o.asTest α (ceiling α M) z‖ ∂intensity 2 α) =
      linearCost D * size α M := by
  have hi := (integrable_mark_above ha (cap_pos ha hb hM)).const_mul (noiseScale α)
  have he (z : Z) : ‖Joint.mark D.data.o.asTest α (ceiling α M) z‖ =
      Stein.product (fun q => |D.data.o.asTest.val q|)
        (fun x => noiseScale α * (Ioi (ceiling α M)).indicator id x) z := by
    have hp : 0 ≤ (Ioi (ceiling α M)).indicator id z.2.2 :=
      indicator_nonneg (fun _ hz => (cap_pos ha hb hM).le.trans (le_of_lt hz)) _
    rw [Real.norm_eq_abs,Joint.mark,markAmplitude,abs_mul,abs_mul,abs_of_nonneg hp,
      abs_of_pos (noiseScale_pos ha hb),Stein.product]
    ring
  simp_rw [he,(Stein.separated D.data.o.asTest.int.abs hi).2,mark_tail ha hb hM]
  rw [linearCost,mul_assoc]

theorem linear_tail {X : Ω → ℝ} (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (hM : 1 ≤ M) (hX : IsIntegral D.data.o.asTest α N P X) :
    Integrable (X - linear D P N α (ceiling α M)) P ∧
    (∫ ω, |X ω - linear D P N α (ceiling α M) ω| ∂P) ≤ linearCost D * size α M := by
  let B := Joint.mark D.data.o.asTest α (ceiling α M)
  have hm : Measurable B :=
    measurable_markAmplitude (D.data.o.asTest.meas.const_mul _) measurableSet_Ioi
  obtain ⟨hi,hh⟩ := Joint.one_cut D.data.o.asTest hN ha (cap_pos ha hb hM)
  have he : X - linear D P N α (ceiling α M) =ᵐ[P] fun ω => single α B (N ω) :=
    (linear_eq D hN ha hb (cap_pos ha hb hM) hX).trans (hh.mono fun _ hω => hω.2)
  have hx := (single_int hN hm hi).congr he.symm
  refine ⟨hx,?_⟩
  have hd := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G:=fun z _ => B z) (hm.comp measurable_fst) (by simp) (fun _ _ _ _ => rfl)
  rw [lintegral_const,measure_univ,mul_one] at hd
  have hw := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hi.hasFiniteIntegral.ne) hd
  erw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,
    ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm (single_int hN hm hi).aestronglyMeasurable] at hw
  rw [←mark_norm D ha hb hM]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hw
  filter_upwards [he] with ω hω
  rw [Real.norm_eq_abs,←hω,Pi.sub_apply]

end NonlinearEW.Sharp.Correction
