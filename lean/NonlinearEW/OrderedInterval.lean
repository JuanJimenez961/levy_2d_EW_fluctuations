import NonlinearEW.OrderedProfileDiff
import NonlinearEW.OrderedWeight

/-!
# Dual mild equation on one interval with a random past factor

The past factor can be unbounded. Its sole moment requirement is
integrability. Independence across the strict time boundary follows from
the Mecke formula in the form of the weighted mean of a heat solution.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}

/-- The elementary finite-mass assumptions on a weighted heat equation. -/
structure HeatData (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) : Prop where
  meas : Measurable w
  harmonic : IsHarmonic heat volume s g
  nonneg : 0 ≤ c
  mass : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c
  weight_finite : ∀ v, w v ≠ ∞
  finite : ∀ q, s ≤ q.1 → g q ≠ ∞

lemma HeatData.restart (h : HeatData α w s g c) (z : Atom (Fin d → ℝ)) :
    HeatData α w z.1 (kprof heat z.1 z.2.1) c :=
  ⟨h.meas,isHarmonic_heat _ _,h.nonneg,h.mass,h.weight_finite,
    fun _ _ => ENNReal.ofReal_ne_top⟩

/-- Dependence on the past is expressed as invariance under a later insertion. -/
def Past (s : ℝ) (F : Env (Fin d → ℝ) → ℝ) :=
  ∀ z m, s < z.1 → F (m + Measure.dirac z) = F m

lemma HeatData.factor_mean (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hm : Measurable F) (hp : Past s F)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ‖F (N ω) * profileVersion α w s g c q (N ω)‖ₑ ∂P) ≤
      (∫⁻ ω, ‖F (N ω)‖ₑ ∂P) * g q := by
  have he := lintegral_mul_sol heat w s g hN isTransitionDensity_heat h.meas h.harmonic
    h.nonneg h.mass (fun m => ‖F m‖ₑ) (hm.comp N.measurable).eNorm
    (fun ω z hz => congrArg (fun a : ℝ => ‖a‖ₑ) (hp z _ hz)) q hq
  refine le_trans (lintegral_mono_ae ?_) he.le
  filter_upwards [ae_finitize_eq hN] with ω hn
  simp only [eNorm_mul,profileVersion,hn,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

lemma HeatData.link_integral (h : HeatData α w s g c) (q : ℝ × (Fin d → ℝ)) :
    (∫⁻ z, link heat w s q z * g (z.1,z.2.1) ∂intensity d α) =
      ENNReal.ofReal c * g q * ENNReal.ofReal (q.1-s) := by
  have he := lintegral_link_mul heat w s g (ν:=levyMeasure α) isTransitionDensity_heat h.meas
    h.harmonic q (G:=fun _ => 1) measurable_const
  simpa only [h.mass,one_mul,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,intensity]
    using he

def intervalStep (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (c : ℝ)
    (q : ℝ × (Fin d → ℝ)) (F : Env (Fin d → ℝ) → ℝ) (z : Atom (Fin d → ℝ))
    (m : Env (Fin d → ℝ)) :=
  (link heat w s q z).toReal * (F m * profileVersion α w s g c (z.1,z.2.1) m)

lemma intervalStep_eq (q : ℝ × (Fin d → ℝ)) (z : Atom (Fin d → ℝ)) (m : Env (Fin d → ℝ)) :
    intervalStep α w s g c q F z m =
      F m * fieldLink w s q (profileVersion α w s g c) z m := by
  rw [intervalStep,fieldLink,mul_left_comm]

lemma HeatData.intervalStep_meas (h : HeatData α w s g c)
    (q : ℝ × (Fin d → ℝ)) (hm : Measurable F) :
    Measurable (uncurry (intervalStep α w s g c q F)) := by
  simp only [uncurry_def,intervalStep_eq]
  exact (hm.comp measurable_snd).mul (measurable_fieldLink h.meas s q
    (measurable_profileVersion α h.meas s c h.harmonic.measurable))

lemma intervalStep_pred (q : ℝ × (Fin d → ℝ)) (hp : Past s F) :
    IsPredictableFun (intervalStep α w s g c q F) := by
  intro z u m hz
  by_cases hs : s < z.1
  · simp only [intervalStep,hp u m (hs.trans_le hz),profileVersion_add_dirac α w s g c (z.1,z.2.1) u m hz]
  · simp [intervalStep,link,hs]

lemma HeatData.intervalStep_first (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hm : Measurable F) (hp : Past s F)
    (hi : Integrable (fun ω => F (N ω)) P) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ∫⁻ z, ‖intervalStep α w s g c q F z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞ := by
  let L := ∫⁻ ω, ‖F (N ω)‖ₑ ∂P
  have hl : L ≠ ∞ := hi.hasFiniteIntegral.ne
  have hm' : Measurable (uncurry fun ω z => ‖intervalStep α w s g c q F z (N ω)‖ₑ) :=
    ((measurable_comp_kernel (N:=N) (h.intervalStep_meas q hm)).comp measurable_swap).eNorm
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  have hr := (h.link_integral q).trans_ne (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.finite q hq)) ENNReal.ofReal_ne_top)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hl hr) ?_
  rw [← lintegral_const_mul' _ _ hl]
  apply lintegral_mono
  intro z
  by_cases hz : s < z.1
  · have hlk : ‖(link heat w s q z).toReal‖ₑ ≠ ∞ := eNorm_ne_top
    dsimp only [intervalStep]
    simp_rw [eNorm_mul (link heat w s q z).toReal]
    rw [lintegral_const_mul' _ _ hlk,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      mul_left_comm L]
    exact mul_le_mul' ENNReal.ofReal_toReal_le
      (h.factor_mean hN hm hp (z.1,z.2.1) hz.le)
  · simp [intervalStep,link,hz]

theorem interval_duality (h : HeatData α w s g c) (hN : SatisfiesMecke N P (intensity d α))
    (hm : Measurable F) (hp : Past s F) (hi : Integrable (fun ω => F (N ω)) P)
    (hH : Measurable H) (hB : ∀ m, |H m| ≤ B)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫ ω, F (N ω) * profileVersion α w s g c q (N ω) * H (N ω) ∂P) =
      (g q).toReal * (∫ ω, F (N ω) * H (N ω) ∂P) +
      ∫ z, (link heat w s q z).toReal *
        (∫ ω, F (N ω) * profileVersion α w s g c (z.1,z.2.1) (N ω) *
          diff z H (N ω) ∂P) ∂intensity d α := by
  let G := intervalStep α w s g c q F
  let μ := intensity d α
  have hG : Measurable (uncurry G) := h.intervalStep_meas q hm
  have hgp : IsPredictableFun G := intervalStep_pred q hp
  have hgi := h.intervalStep_first hN hm hp hi q hq
  have hiG : Integrable (fun ω => compInt G μ (N ω)) P :=
    ⟨(measurable_compInt_kernel N hG).aestronglyMeasurable,
      (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ) hG (by simp) hgp).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hgi.lt_top)⟩
  have hd : Measurable (fun v : Atom (Fin d → ℝ) × Ω => H (N v.2 + Measure.dirac v.1)) :=
    hH.comp ((N.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst))
  have he := compInt_mul_observable hN hG hgp hgi H (hH.comp N.measurable) hd hB
  have hU := ae_compInt_profile hN h.meas h.harmonic h.nonneg h.mass q hq (h.finite q hq)
  have hfactor (m : Env (Fin d → ℝ)) : compInt G μ m =
      F m * compInt (fieldLink w s q (profileVersion α w s g c)) μ m := by
    simp only [compInt,G,intervalStep_eq,integral_const_mul,mul_sub]
  have he' : (∫ ω, compInt G μ (N ω) * H (N ω) ∂P) =
      ∫ z, (link heat w s q z).toReal *
        (∫ ω, F (N ω) * profileVersion α w s g c (z.1,z.2.1) (N ω) *
          diff z H (N ω) ∂P) ∂μ := by
    refine he.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [G,intervalStep,diff,mul_assoc,integral_const_mul]
  rw [← he',← integral_const_mul,← integral_add ((mul_observable hi hH hB).const_mul _) (mul_observable hiG hH hB)]
  apply integral_congr_ae
  filter_upwards [ae_finitize_eq hN,hU] with ω hn hu
  rw [hfactor]
  unfold μ
  rw [hu]
  simp only [profileVersion,hn]
  ring

end NonlinearEW.Ordered
