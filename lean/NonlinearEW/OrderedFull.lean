import NonlinearEW.OrderedLower
import NonlinearEW.PAMLimit

/-!
# Removing the lower cutoff for a point source

The mark filtration also works for an unbounded harmonic initial
profile with finite values. This includes the point-to-point heat
kernel. The construction gives a measurable version, with the same
inverse levels used in the bounded-profile theory.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}

def upper (α β a s : ℝ) (g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞)
    (q : ℝ × (Fin 2 → ℝ)) (m : Env (Fin 2 → ℝ)) :=
  sol heat (weightTop β a) s g (massTop α β a) m q

def upperStep (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β s : ℝ)
    (g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞) (q : ℝ × (Fin 2 → ℝ)) (k : ℕ) (ω : Ω) :=
  (upper α β (invLevel k) s g q (N ω)).toReal

def full (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β s : ℝ)
    (g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞) (q : ℝ × (Fin 2 → ℝ)) (ω : Ω) :=
  liminf (fun k => upperStep N α β s g q k ω) atTop

lemma full_profile (m : Profile) (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β : ℝ) :
    full N α β 0 m.val = m.full N α β := rfl

lemma measurable_upper (hg : Measurable g) (q : ℝ × (Fin 2 → ℝ)) :
    Measurable (fun ω => upper α β a s g q (N ω)) :=
  (measurable_sol_kernel heat (weightTop β a) s g measurable_heat
    (measurable_weightTop β a) hg (massTop α β a) N).comp
      (measurable_const.prodMk measurable_id)

lemma measurable_full (hg : Measurable g) : Measurable (uncurry (full N α β s g)) :=
  Measurable.liminf fun k => (measurable_sol_kernel heat (weightTop β (invLevel k)) s g
    measurable_heat (measurable_weightTop _ _) hg (massTop α β (invLevel k)) N).ennreal_toReal

lemma upper_mean (hN : SatisfiesMecke N P (intensity 2 α)) (hg : IsHarmonic heat volume s g)
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hq : s ≤ q.1) :
    (∫⁻ ω, upper α β b s g q (N ω) ∂P) = g q :=
  lintegral_sol heat _ s g hN isTransitionDensity_heat (measurable_weightTop β b) hg
    (massTop_nonneg ha hβ hb) (lintegral_weightTop ha hβ hb) q hq

lemma upper_above (α β a s : ℝ) (g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞)
    (q : ℝ × (Fin 2 → ℝ)) (m : Env (Fin 2 → ℝ)) :
    upper α β a s g q m = sol heat (weightAll β) s g (massTop α β a) (above a m) q := by
  unfold above
  rw [← sol_indicator heat (weightAll β) s g measurableSet_Ioi]
  rfl

lemma upper_project_le (hN : SatisfiesMecke N P (intensity 2 α)) (hg : IsHarmonic heat volume s g)
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hq : s ≤ q.1)
    {E : Set Ω} (hE : MeasurableSet[markInfo N b] E) :
    (∫⁻ ω in E, upper α β a s g q (N ω) ∂P) ≤ ∫⁻ ω in E, upper α β b s g q (N ω) ∂P := by
  obtain ⟨hE,D,hD⟩ := hE
  let H := fun m => D.indicator (fun _ => (1:ℝ≥0∞)) (above b m)
  have he : (fun ω => H (N ω)) = E.indicator fun _ => 1 := by
    funext ω
    by_cases h : ω ∈ E
    · exact (indicator_of_mem ((hD ω).mp h) _).trans (indicator_of_mem h (fun _ => (1:ℝ≥0∞))).symm
    · exact (indicator_of_notMem (mt (hD ω).mpr h) _).trans (indicator_of_notMem h _).symm
  have hm : Measurable (fun ω => H (N ω)) := he.symm ▸ measurable_const.indicator hE
  have hM : MeckeOn (afterSet (Ioc a b) s) N (P.withDensity fun ω => H (N ω))
      ((volume : Measure ℝ).prod ((volume : Measure (Fin 2 → ℝ)).prod (levyMeasure α))) := by
    apply (meckeOn_of_satisfiesMecke hN _).withDensity H hm
    intro ω z hz
    unfold H above
    rw [restrict_add_dirac_of_notMem (measurableSet_markSet measurableSet_Ioi) _
      (fun h => not_lt.mpr hz.1.2 h)]
  have hc : ∫⁻ z in Ioc a b, weightAll β z ∂levyMeasure α = ENNReal.ofReal (mass α β a b) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    exact lintegral_weight hα hβ ha hab
  have hp := lintegral_sol_restrict_add_le heat (weightAll β) s g
    (measurableSet_markSet (X:=Fin 2 → ℝ) (measurableSet_Ioi (a:=b)))
    (measurableSet_Ioc (a:=a) (b:=b)) (fun _ hz h => not_le.mpr hz h.2) hM
    isTransitionDensity_heat (measurable_weightAll β) hg (massTop α β b)
    (mass_nonneg hα hβ ha hab) hc q hq
  rw [he,withDensity_indicator hE,show (fun _ : Ω => (1:ℝ≥0∞)) = 1 from rfl,withDensity_one] at hp
  simp_rw [restrict_markSet_Ioi_add hab,add_comm (massTop α β b),mass_add_massTop] at hp
  simp_rw [upper_above]
  exact hp

lemma upper_project (hN : SatisfiesMecke N P (intensity 2 α)) (hg : IsHarmonic heat volume s g)
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hq : s ≤ q.1) (hf : g q ≠ ∞)
    {E : Set Ω} (hE : MeasurableSet[markInfo N b] E) :
    (∫⁻ ω in E, upper α β a s g q (N ω) ∂P) = ∫⁻ ω in E, upper α β b s g q (N ω) ∂P := by
  have he (r) (hr : 0 < r) :=
    (lintegral_add_compl (μ:=P) (fun ω => upper α β r s g q (N ω))
      (show MeasurableSet E from hE.1)).trans (upper_mean hN hg hα hβ hr hq)
  have hc := upper_project_le hN hg hα hβ ha hab hq hE.compl
  have hn := ne_top_of_le_ne_top hf (le_add_self.trans (he a ha).le)
  exact (upper_project_le hN hg hα hβ ha hab hq hE).antisymm
    (ENNReal.le_of_add_le_add_right hn ((add_le_add le_rfl hc).trans_eq
      ((he b (ha.trans_le hab)).trans (he a ha).symm)))

lemma upper_adapted (hg : Measurable g) (q : ℝ × (Fin 2 → ℝ)) :
    StronglyAdapted (marks N) (upperStep N α β s g q) := by
  intro k
  apply Measurable.stronglyMeasurable
  intro E hE
  refine ⟨(measurable_upper (N:=N) (α:=α) (β:=β) (a:=invLevel k) (s:=s) hg q).ennreal_toReal hE,
    {m | (sol heat (weightAll β) s g (massTop α β (invLevel k)) m q).toReal ∈ E},?_⟩
  intro ω
  simp only [mem_preimage,upperStep,upper_above,mem_ofPred_eq]

lemma upper_integrable (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : IsHarmonic heat volume s g) (hα : 1 < α) (hβ : 0 ≤ β)
    (hq : s ≤ q.1) (hf : g q ≠ ∞) (k : ℕ) : Integrable (upperStep N α β s g q k) P :=
  integrable_toReal_of_lintegral_ne_top (measurable_upper hg.measurable q).aemeasurable
    ((upper_mean hN hg hα hβ (invLevel_pos k) hq).trans_ne hf)

theorem upper_martingale (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : IsHarmonic heat volume s g) (hα : 1 < α) (hβ : 0 ≤ β)
    (hq : s ≤ q.1) (hf : g q ≠ ∞) :
    Martingale (upperStep N α β s g q) (marks N) P := by
  refine martingale_of_setIntegral_eq_succ (upper_adapted hg.measurable q)
    (upper_integrable hN hg hα hβ hq hf) ?_
  intro k E hE
  have he (j : ℕ) : ∫ ω in E, upperStep N α β s g q j ω ∂P =
      (∫⁻ ω in E, upper α β (invLevel j) s g q (N ω) ∂P).toReal :=
    integral_toReal (measurable_upper hg.measurable q).aemeasurable
      (ae_restrict_of_ae (ae_lt_top (measurable_upper hg.measurable q)
        ((upper_mean hN hg hα hβ (invLevel_pos j) hq).trans_ne hf)))
  rw [he,he,upper_project hN hg hα hβ (invLevel_pos (k+1)) (invLevel_anti k) hq hf hE]

theorem upper_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : IsHarmonic heat volume s g) (hα : 1 < α) (hβ : 0 ≤ β)
    (hq : s ≤ q.1) (hf : g q ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun k => upperStep N α β s g q k ω) atTop (𝓝 (full N α β s g q ω)) := by
  have hb : ⨆ k, eLpNorm (upperStep N α β s g q k) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun k => ?_) hf.lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm (upper_integrable hN hg hα hβ hq hf k).aestronglyMeasurable,
      ← upper_mean hN hg hα hβ (invLevel_pos k) hq]
    refine lintegral_mono fun ω => ?_
    simp only [upperStep,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  filter_upwards [(upper_martingale hN hg hα hβ hq hf).submartingale.ae_tendsto_limitProcess hb]
    with ω hw
  unfold full
  rw [hw.liminf_eq]
  exact hw

end NonlinearEW.Ordered
