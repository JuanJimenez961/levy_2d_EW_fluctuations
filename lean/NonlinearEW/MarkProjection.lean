import NonlinearEW.MarkFiltration

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Profile
variable (m : Profile)


/-- Observing only marks above b, the extra band (a,b] can be averaged
by the Mecke equation in the weighted probability measure. -/
theorem project_le (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0≤β) {b : ℝ} (ha : 0<a) (hab : a≤b)
    (q : SpaceTime 2) (hq : 0≤q.1) {s : Set Ω} (hs : MeasurableSet[markInfo N b] s) :
    ∫⁻ ω in s, m.top α β a (N ω) q ∂P ≤ ∫⁻ ω in s, m.top α β b (N ω) q ∂P := by
  obtain ⟨hs,D,hD⟩ := hs
  let H : Env → ℝ≥0∞ := fun n => D.indicator (fun _ => 1) (above b n)
  have heq : (fun ω => H (N ω)) = s.indicator fun _ => 1 := by
    ext ω
    by_cases h : ω ∈ s
    · exact (indicator_of_mem ((hD ω).mp h) _).trans (indicator_of_mem h (fun _ => (1 : ℝ≥0∞))).symm
    · exact (indicator_of_notMem (mt (hD ω).mpr h) _).trans (indicator_of_notMem h _).symm
  have hH : Measurable fun ω => H (N ω) := heq.symm ▸ measurable_const.indicator hs
  have hMo : MeckeOn (afterSet (Ioc a b) 0) N (P.withDensity fun ω => H (N ω))
      ((volume : Measure ℝ).prod ((volume : Measure (Space 2)).prod (levyMeasure α))) := by
    apply (meckeOn_of_satisfiesMecke hN _).withDensity H hH
    intro ω p hp
    unfold H above
    rw [restrict_add_dirac_of_notMem (measurableSet_markSet measurableSet_Ioi) _
      (fun h => not_lt.mpr hp.1.2 h)]
  have hC : ∫⁻ z in Ioc a b, weightAll β z ∂(levyMeasure α) = ENNReal.ofReal (mass α β a b) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    exact lintegral_weight hα hβ ha hab
  have h := lintegral_sol_restrict_add_le heat (weightAll β) 0 m.val
    (measurableSet_markSet (X := Space 2) (measurableSet_Ioi (a := b)))
    (measurableSet_Ioc (a := a) (b := b)) (fun p hp hp' => not_le.mpr hp hp'.2) hMo
    isTransitionDensity_heat (measurable_weightAll β) m.heatFlow (massTop α β b)
    (mass_nonneg hα hβ ha hab) hC q hq
  have hmass : massTop α β b + mass α β a b = massTop α β a := by
    rw [add_comm, mass_add_massTop]
  rw [heq, withDensity_indicator hs, show (fun _ : Ω => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at h
  simp_rw [restrict_markSet_Ioi_add hab, hmass] at h
  simp_rw [m.above_eq]
  exact h

theorem project (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0≤β) {b : ℝ} (ha : 0<a) (hab : a≤b)
    (q : SpaceTime 2) (hq : 0≤q.1) {s : Set Ω} (hs : MeasurableSet[markInfo N b] s) :
    ∫⁻ ω in s, m.top α β a (N ω) q ∂P = ∫⁻ ω in s, m.top α β b (N ω) q ∂P := by
  have sum (c : ℝ) (hc : 0<c) :=
    (lintegral_add_compl (μ := P) (fun ω => m.top α β c (N ω) q)
      (show MeasurableSet s from hs.1)).trans (top_mean m hN hα hβ hc q hq)
  have hc := m.project_le hN hα hβ ha hab q hq hs.compl
  have hf := ne_top_of_le_ne_top (m.finite q hq) (le_add_self.trans (sum a ha).le)
  exact (m.project_le hN hα hβ ha hab q hq hs).antisymm
    (ENNReal.le_of_add_le_add_right hf ((add_le_add le_rfl hc).trans_eq
      ((sum b (ha.trans_le hab)).trans (sum a ha).symm)))


variable {q : SpaceTime 2}

theorem step_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α) (hβ : 0≤β)
    (hq : 0≤q.1) (k : ℕ) : Integrable (m.step N α β q k) P := by
  have hm := m.top_at (N:=N) (α:=α) (β:=β) (a:=invLevel k) q
  exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by
    rw [top_mean m hN hα hβ (invLevel_pos k) q hq]
    exact m.finite q hq)

theorem martingale (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) :
    Martingale (m.step N α β q) (marks N) P := by
  refine martingale_of_setIntegral_eq_succ (m.adapted N α β q)
    (m.step_int hN hα hβ hq) ?_
  intro k s hs
  have conv (j : ℕ) : ∫ ω in s, m.step N α β q j ω ∂P =
      (∫⁻ ω in s, m.top α β (invLevel j) (N ω) q ∂P).toReal :=
    integral_toReal (m.top_at q).aemeasurable
      (ae_restrict_of_ae (top_finite m hN hα hβ (invLevel_pos j) q hq))
  rw [conv,conv,m.project hN hα hβ (invLevel_pos (k+1)) (invLevel_anti k) q hq hs]

theorem step_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) :
    ⨆ k, eLpNorm (m.step N α β q k) 1 P < ∞ := by
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (lt_top_iff_ne_top.mpr (m.finite q hq))
  rw [eLpNorm_one_eq_lintegral_eNorm (m.step_int hN hα hβ hq k).aestronglyMeasurable,
    ← top_mean m hN hα hβ (invLevel_pos k) q hq]
  apply lintegral_mono
  intro ω
  dsimp only [step]
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

end Profile
end White
end NonlinearEW
