import NonlinearEW.CorrectionPointBound
import NonlinearEW.CorrectionEnergyBand

/-! The diagonal contribution to the quadratic mixed moment at a finite lower cutoff. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def jointCost (M C α β : ℝ) :=
  C*D.bound*rms D M α β + Vcost D α β M C

def secondBudget (M C α β : ℝ) :=
  jointCost D M C α β * (b₀ D M * fluctScale α β) + C * D.bound * weightedMass D α β M

lemma wt_le (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (b : ℝ) (z : Z) :
    wt α a b z ≤ wt α 0 b z := by
  by_cases hz : z.2.2 ∈ Ioc a b
  · have hz' : z.2.2 ∈ Ioc (0:ℝ) b := ⟨ha.trans_lt hz.1,hz.2⟩
    simp [wt,mark,hz,hz']
  · simp only [wt,mark,indicator_of_notMem hz]
    exact mark_nn hα h₂ le_rfl b z.2.2

def bandMass (α β a M : ℝ) :=
  ∫ v : Z × Z, (kept D α β a (ceiling α M) (gap α) v.1 v.2)^2 ∂two α

lemma jointCost_nn (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M) (hc : 0 ≤ C) :
    0 ≤ jointCost D M C α β := by
  unfold jointCost Vcost rms
  positivity [bound_nn D, contraction_nn D (zero_le_one.trans hM), fluctScale_pos hα h₂ hβ]

variable {d e : ℝ → ℝ}

set_option maxHeartbeats 400000 in
lemma second_estimate (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ ceiling α M)
    (hM : 1 ≤ M) (hmax : ceiling α M ≤ cutHeight β)
    (h : Smooth F d e C) (hc : ∀ x, |F x| ≤ 1) :
    let b := ceiling α M
    let L := kept D α β a b (gap α)
    |(∫ ω, double α L (N ω)^2 * F (J D α a b (N ω)) ∂P) -
      (∫ ω, F (J D α a b (N ω)) ∂P)*bandMass D α β a M| ≤ secondBudget D M C α β := by
  intro b L
  let L₀ := kept D α β 0 b (gap α)
  let J₀ := ∫ ω, F (J D α a b (N ω)) ∂P
  have hpos := gap_pos h₂
  have hle := (gap_bound hα h₂).1
  have hL := kept_pair D hα h₂ hβ ha hb (gap α)
  have hT : b ≤ M * Stein.cutoff α := le_rfl
  have hs := double_abs D hN hα h₂ hβ ha hb hM hT hpos hle hmax
  obtain ⟨R,hr,hl⟩ := row_ok D hN hα h₂ hβ ha hb hM hT hpos hle hmax
  obtain ⟨hi,he⟩ := mixed_square hL hN (trans_meas h) hc (q_meas D α a b) hr hl
    (q_int D hα h₂ ha hb) hs.1
  have hj := keptMass_band_integrable D hα h₂ hβ hM ha.le
  have hk := weightedMass_integrable D hα h₂ hβ hM
  have hu : Budget (two α) (fun v : Z × Z =>
      (wt α 0 b v.1 + wt α 0 b v.2) * (L₀ v.1 v.2)^2) (weightedMass D α β M) :=
    ⟨hk,(integral_prod _ hk).le⟩
  have hv := (budgets D hα h₂ hβ ha hb hM hT (gap α)).1
  have ht := mul_nonneg h.nn (bound_nn D)
  have hB := (hv.mul (jointCost_nn D hα h₂ hβ hM h.nn)).add (hu.mul ht)
  erw [he,bandMass,← integral_const_mul]
  erw [← integral_sub hi (hj.const_mul J₀)]
  refine hB.abs_int ?_
  filter_upwards [point_bound D hN hα h₂ hβ ha hb hM hT hpos hle hmax h hc] with v hv
  refine hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht))
  refine mul_le_mul (add_le_add (wt_le hα h₂ ha.le b v.1) (wt_le hα h₂ ha.le b v.2))
    ?_ (sq_nonneg _) (add_nonneg (mark_nn hα h₂ le_rfl b _) (mark_nn hα h₂ le_rfl b _))
  exact kept_sq_le D ha.le α β b (gap α) v.1 v.2

end NonlinearEW.Sharp.Correction
