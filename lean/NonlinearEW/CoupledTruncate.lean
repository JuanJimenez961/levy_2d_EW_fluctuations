import NonlinearEW.CoupledWhite

/-!
# Bounded finite-horizon approximation for mixed noise projections

The common cutoff acts on time, spatial location and amplitude. Each
fixed approximation is an admissible endpoint for the time-cell estimates.
The sequence works simultaneously for all strengths and spatial probes.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledLaw
open NonlinearEW.Positive (Endpoint Plane)

def cutoffTime (n : ℕ) := (n:ℝ)+1

theorem cutoffTime_pos (n : ℕ) : 0 < cutoffTime n := by unfold cutoffTime; positivity

def spatialCap (n : ℕ) : Plane → ℝ :=
  (Metric.ball 0 (cutoffTime n)).indicator (fun _ => cutoffTime n)

def cutoffMass (n : ℕ) := ∫ y, spatialCap n y

lemma spatialCap_int (n : ℕ) : Integrable (spatialCap n) :=
  (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (integrableOn_const measure_ball_lt_top.ne)

lemma spatialCap_nn (n : ℕ) (y : Plane) : 0 ≤ spatialCap n y :=
  Set.indicator_nonneg (fun _ _ => (cutoffTime_pos n).le) _

variable (Z : Test 2)

def cutoffSet (n : ℕ) : Set (SpaceTime 2) :=
  {q | q.1 ∈ Ioo 0 (cutoffTime n) ∧ q.2 ∈ Metric.ball 0 (cutoffTime n) ∧
    ‖Z.val q‖ ≤ cutoffTime n}

lemma cutoffSet_meas (n : ℕ) : MeasurableSet (cutoffSet Z n) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd Metric.isOpen_ball.measurableSet).inter
      (measurableSet_le Z.meas.norm measurable_const))

def truncated (n : ℕ) : Test 2 where
  val := (cutoffSet Z n).indicator Z.val
  meas := Z.meas.indicator (cutoffSet_meas Z n)
  int := Z.int.indicator (cutoffSet_meas Z n)
  sq := by
    refine Z.sq.mono' (((Z.meas.indicator (cutoffSet_meas Z n)).pow_const (2:ℕ)).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h : q ∈ cutoffSet Z n
    · rw [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

lemma truncated_eq (n : ℕ) {q : SpaceTime 2} (h : q ∈ cutoffSet Z n) :
    (truncated Z n).val q = Z.val q := Set.indicator_of_mem h _

lemma truncated_zero (n : ℕ) {q : SpaceTime 2} (h : q ∉ cutoffSet Z n) :
    (truncated Z n).val q = 0 := Set.indicator_of_notMem h _

lemma truncated_slab (n : ℕ) (q : SpaceTime 2) (h : q.1 ∉ Ioo 0 (cutoffTime n)) :
    (truncated Z n).val q = 0 :=
  truncated_zero Z n (fun hq => h hq.1)

theorem truncated_future (n : ℕ) : Transport.future (truncated Z n) :=
  fun q h => truncated_slab Z n q fun hq => (not_lt.mpr h) hq.1

lemma truncated_cap (n : ℕ) (s : ℝ) (y : Plane) :
    ‖(truncated Z n).val (s,y)‖ ≤ spatialCap n y := by
  by_cases h : (s,y) ∈ cutoffSet Z n
  · rw [truncated_eq Z n h,spatialCap,Set.indicator_of_mem h.2.1]
    exact h.2.2
  rw [truncated_zero Z n h,norm_zero]
  exact spatialCap_nn n y

theorem truncated_endpoint (n : ℕ) :
    Endpoint (cutoffTime n) (truncated Z n).val (cutoffTime n) (cutoffMass n) := by
  have hi (s : ℝ) : Integrable (fun y => (truncated Z n).val (s,y)) :=
    (spatialCap_int n).mono'
      ((truncated Z n).meas.comp (measurable_const.prodMk measurable_id :
        Measurable fun y : Plane => (s,y))).aestronglyMeasurable
      (ae_of_all _ (truncated_cap Z n s))
  refine ⟨(truncated Z n).meas,truncated_slab Z n,?_,hi,?_⟩
  · intro q
    by_cases h : q ∈ cutoffSet Z n
    · rw [truncated_eq Z n h]
      exact h.2.2
    rw [truncated_zero Z n h,norm_zero]
    exact (cutoffTime_pos n).le
  exact fun s => integral_mono (hi s).norm (spatialCap_int n) (truncated_cap Z n s)

variable (hZ : Transport.future Z)
include hZ

theorem truncated_eventually (q : SpaceTime 2) :
    ∀ᶠ n in atTop, (truncated Z n).val q = Z.val q := by
  rcases le_or_gt q.1 0 with hs|hs
  · exact Eventually.of_forall fun n => ((truncated_future Z n) q hs).trans (hZ q hs).symm
  have he (r : ℝ) : ∀ᶠ n in atTop, r < cutoffTime n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop r)]
      with n hn
    exact hn.trans_lt (lt_add_one _)
  filter_upwards [he q.1,he (dist q.2 0),he ‖Z.val q‖] with n ht hx hb
  exact truncated_eq Z n ⟨⟨hs,ht⟩,Metric.mem_ball.mpr hx,hb.le⟩

theorem truncated_shift (B : Test 2) :
    Tendsto (fun n => ∫ q, (B.val q + (truncated Z n).val q)^2)
      atTop (𝓝 (∫ q, (B.val q + Z.val q)^2)) := by
  have hi : Integrable (fun q => (B.val q + Z.val q)^2) := by
    simpa only [Coupled.addTest_val] using (Coupled.addTest B Z).sq
  apply tendsto_integral_of_dominated_convergence (fun q =>
    (B.val q + Z.val q)^2 + (B.val q)^2)
  · exact fun n => ((B.meas.add (truncated Z n).meas).pow_const (2:ℕ)).aestronglyMeasurable
  · exact hi.add B.sq
  · intro n
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h : q ∈ cutoffSet Z n
    · rw [truncated_eq Z n h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [truncated_zero Z n h,add_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ae_of_all _ fun q => tendsto_const_nhds.congr' ?_
  filter_upwards [truncated_eventually Z hZ q] with n hn
  rw [hn]

theorem truncated_variance :
    Tendsto (fun n => ((Coupled.addTest (truncated Z n) Z.opposite).variance:ℝ))
      atTop (𝓝 0) := by
  have he := truncated_shift Z hZ Z.opposite
  simp only [Test.opposite,neg_add_cancel,zero_pow (by decide : 2 ≠ 0),integral_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change _ = ∫ q, ((Coupled.addTest (truncated Z n) Z.opposite).val q)^2
  simp only [Coupled.addTest_val,Test.opposite,add_comm]

theorem truncated_energy {ι : Type*} [Fintype ι] (g : ℝ) (D : ι → Flat.Probe) (c : ι → ℝ) :
    Tendsto (fun n => Coupled.energy g (truncated Z n) D c)
      atTop (𝓝 (Coupled.energy g Z D c)) :=
  (truncated_shift Z hZ (Coupled.response D c)).add_const _

end NonlinearEW.CoupledLaw
