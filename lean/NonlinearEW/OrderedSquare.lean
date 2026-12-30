import NonlinearEW.OrderedConcat
import NonlinearEW.PositiveFourthLimit

/-!
# Ordered products on the square-integrable domain

Support alone is used to separate the time intervals. Both kernels may
have infinite first absolute moment.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}
open NonlinearEW.Positive.Moment (spanCut spanCut_domain spanCut_tendsto)
open scoped RealInnerProductSpace

section
variable {D : Type*} [MeasurableSpace D] {ν : Measure D} {f : D → ℝ}

/-- A specified representative of a square-integrable kernel. -/
structure Square (ν : Measure D) (f : D → ℝ) : Prop where
  meas : Measurable f
  lp : MemLp f 2 ν

lemma Domain.square (h : Domain ν f) : Square ν f := ⟨h.meas,h.lp⟩

theorem Square.finite (h : Square ν f) : (∫⁻ a, ‖f a‖ₑ ^ 2 ∂ν) ≠ ∞ := by
  simp_rw [← eNorm_pow]
  exact ((memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mp h.lp).hasFiniteIntegral.ne

theorem Square.of_finite (hm : Measurable f) (h : (∫⁻ a, ‖f a‖ₑ ^ 2 ∂ν) ≠ ∞) :
    Square ν f := by
  simp_rw [← eNorm_pow] at h
  exact ⟨hm, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const _).aestronglyMeasurable,h.lt_top⟩⟩

lemma Square.tendsto (h : Square ν f) {g : ℕ → D → ℝ} (hg : ∀ i, Square ν (g i))
    (h₀ : ∀ i a, g i a = f a ∨ g i a = 0) (he : ∀ a, ∀ᶠ i in atTop, g i a = f a) :
    Tendsto (fun i => (hg i).lp.toLp (g i)) atTop (𝓝 (h.lp.toLp f)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (fun i => (hg i).lp) f h.lp]
  have hlim : Tendsto (fun i => ∫⁻ a, ‖(g i - f) a‖ₑ ^ 2 ∂ν) atTop
      (𝓝 (∫⁻ _ : D, (0:ℝ≥0∞) ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun a => ‖f a‖ₑ ^ 2)
      ?_ ?_ h.finite ?_
    · exact Eventually.of_forall fun n => ((hg n).meas.sub h.meas).eNorm.pow_const _
    · filter_upwards with i
      filter_upwards with a
      rcases h₀ i a with hh | hh <;> simp [hh]
    · filter_upwards with a
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he a] with i hi
      simp [hi]
  rw [lintegral_zero] at hlim
  have hp := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hp
  refine hp.congr fun i => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    ((hg i).meas.sub h.meas).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [comp_apply,ENNReal.rpow_two]

end

section
variable {D : Type} [MeasurableSpace D] {ν : Measure D} {f : D → ℝ}

lemma spanCut_choice [SigmaFinite ν] (i : ℕ) (a : D) :
    spanCut ν f i a = f a ∨ spanCut ν f i a = 0 := by
  by_cases ha : a ∈ spanningSets ν i <;> simp [spanCut,ha]

lemma spanCut_eventually [SigmaFinite ν] (a : D) : ∀ᶠ i in atTop, spanCut ν f i a = f a := by
  filter_upwards [eventually_mem_spanningSets ν a] with i hi
  simp [spanCut,hi]

end

omit [Zero X] in
lemma Inside.span (h : Inside k A F) (ν : Measure (Path X)) [SigmaFinite ν] (i : ℕ) :
    Inside k A (spanCut ν F i) :=
  h.of_nonzero fun p hn he => hn (by rcases spanCut_choice (ν:=ν) (f:=F) i p with h | h <;> simp [h,he])

theorem concat_enorm (hF : Measurable F) (hG : Measurable G)
    (h : Inside k (future s) F) (h' : Inside l (past s) G) (hst : s ≤ t)
    {n : ℕ} (hn : n ≠ 0) :
    (∫⁻ p, ‖concat k F G p‖ₑ ^ n ∂simplex μ (k+l) t) =
      (∫⁻ p, ‖F p‖ₑ ^ n ∂simplex μ k t) * (∫⁻ q, ‖G q‖ₑ ^ n ∂simplex μ l s) := by
  simp only [concat,eNorm_mul,mul_pow]
  exact concat_lintegral (hF.eNorm.pow_const n) (hG.eNorm.pow_const n)
    (h.of_nonzero fun _ ha he => ha (by simp [he,hn]))
    (h'.of_nonzero fun _ ha he => ha (by simp [he,hn])) hst

theorem Square.concat (hF : Square (simplex μ k t) F) (hG : Square (simplex μ l s) G)
    (h : Inside k (future s) F) (h' : Inside l (past s) G) (hst : s ≤ t) :
    Square (simplex μ (k+l) t) (Ordered.concat k F G) := by
  refine of_finite (measurable_concat k hF.meas hG.meas) ?_
  rw [concat_enorm hF.meas hG.meas h h' hst (by decide)]
  exact ENNReal.mul_ne_top hF.finite hG.finite

theorem Domain.concat (hF : Domain (simplex μ k t) F) (hG : Domain (simplex μ l s) G)
    (h : Inside k (future s) F) (h' : Inside l (past s) G) (hst : s ≤ t) :
    Domain (simplex μ (k+l) t) (Ordered.concat k F G) := by
  refine of_moments (measurable_concat k hF.meas hG.meas) ?_
    (hF.square.concat hG.square h h' hst).finite
  simpa only [pow_one]
    using (concat_enorm (μ:=μ) hF.meas hG.meas h h' hst (by decide : (1:ℕ) ≠ 0)).trans_ne
      (by simpa using ENNReal.mul_ne_top hF.first hG.first)

def Square.variableL2 (hF : Square (simplex μ k t) F) (hN : SatisfiesMecke N P μ) :
    Lp ℝ 2 P := integralL2 hN k t (hF.lp.toLp F)

theorem Square.variance (hF : Square (simplex μ k t) F) (hN : SatisfiesMecke N P μ) :
    (∫ ω, (hF.variableL2 hN ω)^2 ∂P) = ∫ p, F p ^ 2 ∂simplex μ k t := by
  rw [variableL2,integralL2_isometry]
  apply integral_congr_ae
  filter_upwards [hF.lp.coeFn_toLp] with p hp
  rw [hp]

end NonlinearEW.Ordered
