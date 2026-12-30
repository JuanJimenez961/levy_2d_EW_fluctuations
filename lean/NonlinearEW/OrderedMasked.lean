import NonlinearEW.OrderedComparison
import NonlinearEW.OrderedChaos

/-!
# Restricted PAM and the comparison identity

The masked chaos series is an actual measurable random variable on
the original configuration space. Testing it against a bounded observable
gives the mixed-difference identity. Taking the sign of the discrepancy
retains the Möbius defect of the admissibility mask.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}

def maskedKernel (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (χ : ℕ → Path (Fin d → ℝ) → ℝ) (q : ℝ × (Fin d → ℝ))
    (n : ℕ) (p : Path (Fin d → ℝ)) := χ n p * heatKernel w s g n q p

def masked (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (χ : ℕ → Path (Fin d → ℝ) → ℝ) (q : ℝ × (Fin d → ℝ)) :=
  chaos (intensity d α) q.1 (maskedKernel w s g χ q)

lemma measurable_maskedKernel (hw : Measurable w) (hg : Measurable g) (s : ℝ)
    (hχ : Mask χ) (n : ℕ) :
    Measurable (uncurry fun q => maskedKernel w s g χ q n) :=
  ((hχ.meas n).comp measurable_snd).mul (measurable_heatKernel hw hg s n)

theorem measurable_masked (hw : Measurable w) (hg : Measurable g) (s α : ℝ) (hχ : Mask χ) :
    Measurable (uncurry (masked α w s g χ)) := by
  apply measurable_chaos_param (μ:=intensity d α) (f:=fun u => maskedKernel w s g χ u.1)
    measurable_fst.fst _ measurable_snd
  intro n
  exact (measurable_maskedKernel hw hg s hχ n).comp (measurable_fst.fst.prodMk measurable_snd)

theorem HeatData.masked_first (h : HeatData α w s g c) (hχ : Mask χ)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    FirstSeries (intensity d α) q.1 (maskedKernel w s g χ q) := by
  refine ⟨fun n => (hχ.meas n).mul (measurable_heatKernel_at h.meas h.harmonic.measurable s n q),?_⟩
  have he := h.weighted_timeMass q hq 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at he
  refine ne_top_of_le_ne_top he (tsum_le_tsum fun n => ?_)
  rw [← heat_mass h.meas h.harmonic h.mass n q]
  refine mul_le_mul' le_rfl (lintegral_mono fun p => ?_)
  rw [maskedKernel,eNorm_mul]
  exact (mul_le_mul' (hχ.enorm n p) (heatKernel_le _ _ _ _ _ _)).trans_eq (one_mul _)

lemma HeatData.profile_first (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ‖profileVersion α w s g c q (N ω)‖ₑ ∂P) = g q := by
  simpa only [range_zero,D_empty,heatProduct] using
    h.D_mean hN q hq (p:=0) (n:=0) trivial

lemma HeatData.profile_integrable (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    Integrable (fun ω => profileVersion α w s g c q (N ω)) P :=
  ⟨((measurable_profileVersion α h.meas s c h.harmonic.measurable).comp
    (measurable_const.prodMk N.measurable)).aestronglyMeasurable,
    (h.profile_first hN q hq).trans_lt (h.finite q hq).lt_top⟩

theorem HeatData.masked_duality (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫ ω, masked α w s g χ q (N ω) * H (N ω) ∂P) =
      ∑' n, mixedTerm N P α w s g c H χ n q := by
  rw [masked,(h.masked_first hχ q hq).duality hN hH hb,← h.comparison_series hN hH hb hχ q hq]
  exact tsum_congr fun n => (dualTerm_simplex n q).symm

theorem HeatData.masked_difference (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (hχ : Mask χ) (h₀ : χ 0 0 = 1) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫ ω, (masked α w s g χ q (N ω) - profileVersion α w s g c q (N ω)) * H (N ω) ∂P) =
      ∑' n, mixedTerm N P α w s g c H χ (n+1) q := by
  have hi : Integrable (fun ω => masked α w s g χ q (N ω)) P := (h.masked_first hχ q hq).integrable hN
  simp only [sub_mul]
  rw [integral_sub (mul_observable hi hH hb) (mul_observable (h.profile_integrable hN q hq) hH hb),
    h.masked_duality hN hH hb hχ q hq,(h.mixedTerm_summable hN hb hχ q hq).tsum_eq_zero_add,
    mixedTerm_zero,h₀,one_mul,add_sub_cancel_left]

/-- The deterministic total variation bound appearing in the chaos comparison. -/
def defect (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (χ : ℕ → Path (Fin d → ℝ) → ℝ) (q : ℝ × (Fin d → ℝ)) :=
  ∑' n : ℕ, 2^(n+1) * ∫⁻ p, heatProduct w s g (n+1) q p * ‖mobius χ (n+1) p‖ₑ
    ∂simplex (intensity d α) (n+1) q.1

theorem HeatData.masked_bound (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hχ : Mask χ) (h₀ : χ 0 0 = 1)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ‖masked α w s g χ q (N ω) - profileVersion α w s g c q (N ω)‖ₑ ∂P) ≤
      defect α w s g χ q := by
  let f := fun m => masked α w s g χ q m - profileVersion α w s g c q m
  have hm : Measurable f :=
    ((measurable_masked h.meas h.harmonic.measurable s α hχ).comp
      (measurable_const.prodMk measurable_id)).sub
      ((measurable_profileVersion α h.meas s c h.harmonic.measurable).comp
        (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun ω => f (N ω)) P :=
    ((h.masked_first hχ q hq).integrable hN).sub (h.profile_integrable hN q hq)
  let H := fun m => if 0 ≤ f m then (1:ℝ) else -1
  have hH : Measurable H := Measurable.ite (measurableSet_le measurable_const hm)
    measurable_const measurable_const
  have hb : ∀ m, |H m| ≤ 1 := fun _ => by unfold H; split <;> simp
  have he (m) : f m * H m = |f m| := by
    unfold H
    split
    · next h => rw [mul_one,abs_of_nonneg h]
    · next h => rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]
  have hd : (∫ ω, |f (N ω)| ∂P) = ∑' n, mixedTerm N P α w s g c H χ (n+1) q := by
    simp_rw [← he]
    exact h.masked_difference hN hH hb hχ h₀ q hq
  change (∫⁻ ω, ‖f (N ω)‖ₑ ∂P) ≤ _
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun ω => abs_nonneg _),hd]
  refine (Real.ofReal_le_eNorm _).trans (eNorm_tsum_le_tsum_eNorm.trans
    (tsum_le_tsum fun n => ?_))
  simpa only [mul_one,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    using h.mixedTerm_sharp (χ:=χ) hN hb (n+1) q hq

theorem HeatData.masked_sol_bound (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hχ : Mask χ) (h₀ : χ 0 0 = 1)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ‖masked α w s g χ q (N ω) - (sol heat w s g c (N ω) q).toReal‖ₑ ∂P) ≤
      defect α w s g χ q := by
  refine le_trans (lintegral_mono_ae ?_) (h.masked_bound hN hχ h₀ q hq)
  filter_upwards [ae_finitize_eq hN] with ω he
  simp only [profileVersion,he,le_refl]

end NonlinearEW.Ordered
