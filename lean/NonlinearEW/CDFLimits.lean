import Mathlib.Probability.CDF
import NonlinearEW.PrekopaLimit

/-!
# Passing log-concavity to the limit

Only approximation in probability is needed. Each comparison uses the
same shift for both endpoints, so a continuity hypothesis on the limit
law at individual thresholds is unnecessary.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {r s m : ℝ}


/-- Log-concavity in the multiplicative form, also valid where the CDF vanishes. -/
def Mix (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → p+q=1 → ∀ u w : ℝ,
    CDF P Y u ^ p * CDF P Y w ^ q ≤ CDF P Y (p*u+q*w)

theorem Mix.logCDF (hm : Mix P Y) : LogCDF P Y := by
  intro u v w huv hvw hu
  have hw := hu.trans_le (cdf_mono P Y ((huv.trans hvw).le))
  have ha := sub_pos.mpr (huv.trans hvw)
  have hp := div_pos (sub_pos.mpr hvw) ha
  have hq := div_pos (sub_pos.mpr huv) ha
  have h := hm _ _ hp hq (by field_simp; ring) u w
  rw [show (w-v)/(w-u)*u+(v-u)/(w-u)*w = v by field_simp; ring] at h
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hu, Real.log_rpow hw] at e
  field_simp at e
  linarith

omit [IsProbabilityMeasure P] in
theorem Mix.affine (hm : Mix P Y) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Mix P (fun ω => (Y ω-c)/a) := by
  have e : ∀ s, CDF P (fun ω => (Y ω-c)/a) s = CDF P Y (s*a+c) := by
    intro s
    simp only [CDF, div_le_iff₀ ha, sub_le_iff_le_add]
  intro p q hp hq hw u w
  rw [e,e,e, show (p*u+q*w)*a+c = p*(u*a+c)+q*(w*a+c) by linear_combination -c * hw]
  exact hm _ _ hp hq hw _ _

theorem cdf_right (hy : AEMeasurable Y P) (x : ℝ) :
    ContinuousWithinAt (CDF P Y) (Ici x) x := by
  have : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply_of_aemeasurable hy
    MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have e : CDF P Y = ⇑(cdf (P.map Y)) := by
    ext u
    rw [cdf_eq_real, CDF, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hy measurableSet_Iic]
    rfl
  rw [e]
  exact (cdf _).right_continuous x

lemma near_cdf {Z : Ω → ℝ} {δ : ℝ} (he : P.real {ω | δ < |Y ω - Z ω|} ≤ δ) (x : ℝ) :
    CDF P Y x ≤ CDF P Z (x+δ) + δ := by
  refine (measureReal_mono (s₂ := {ω | Z ω ≤ x+δ} ∪ {ω | δ < |Y ω-Z ω|}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl he))
  intro ω hω
  have h1 : Y ω ≤ x := hω
  rcases lt_or_ge δ |Y ω-Z ω| with h|h
  · exact Or.inr h
  exact Or.inl (by linarith [(abs_le.mp h).1] : Z ω ≤ x + δ)

theorem mix_of_approx (hy : AEMeasurable Y P)
    (hap : ∀ δ : ℝ, 0 < δ → ∃ Z, Mix P Z ∧ P.real {ω | δ < |Y ω-Z ω|} ≤ δ) :
    Mix P Y := by
  intro p q hp hq hw u w
  let v := p*u+q*w
  have he : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun x : ℝ => v+x+x) (𝓝[>] 0) (𝓝[≥] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x := v) |>.add he |>.add he), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact show v ≤ v+x+x from by linarith [mem_Ioi.mp hx]
  have hu (z : ℝ) : Tendsto (fun x => max (CDF P Y z-x) 0) (𝓝[>] 0) (𝓝 (CDF P Y z)) := by
    have h := ((tendsto_const_nhds (x := CDF P Y z)).sub he).max (tendsto_const_nhds (x := (0:ℝ)))
    simpa only [sub_zero, max_eq_left (show 0 ≤ CDF P Y z from measureReal_nonneg)] using h
  have hv := ((cdf_right hy v).tendsto.comp ht).add he
  rw [add_zero] at hv
  refine le_of_tendsto_of_tendsto (((hu u).rpow_const (.inr hp.le)).mul
      ((hu w).rpow_const (.inr hq.le))) hv ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨Z,hz,he⟩ := hap δ hδ
  have hb (z : ℝ) : max (CDF P Y z-δ) 0 ≤ CDF P Z (z+δ) :=
    max_le (sub_le_iff_le_add.mpr (near_cdf he z)) measureReal_nonneg
  have e := hz _ _ hp hq hw (u+δ) (w+δ)
  rw [show p*(u+δ)+q*(w+δ) = v+δ by unfold v; linear_combination δ*hw] at e
  have hrev : P.real {ω | δ < |Z ω-Y ω|} ≤ δ := by
    simpa only [abs_sub_comm] using he
  exact (mul_le_mul (Real.rpow_le_rpow (by positivity) (hb u) hp.le)
    (Real.rpow_le_rpow (by positivity) (hb w) hq.le) (by positivity)
    (Real.rpow_nonneg (show 0 ≤ CDF P Z _ from measureReal_nonneg) _)).trans
      (e.trans (near_cdf hrev (v+δ)))

end NonlinearEW.Concentration
