import NonlinearEW.PastEstimate

/-! A bounded test detects collapse at a point, even though the first moment
of the unscaled positive field is always one. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))

def collapse (P : (n : ℕ) → Measure (Ω n)) (N : (n : ℕ) → Kernel (Ω n) (Jump 2))
    [∀ n, IsSFiniteKernel (N n)] (α β : ℕ → ℝ) :=
  ∀ q : SpaceTime 2, 0 < q.1 →
    Tendsto (fun n => ∫ ω, min (Profile.flat.full (N n) (α n) (β n) q ω) 1 ∂P n)
      atTop (𝓝 0)

variable (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < mass D)
    (hc : collapse P N α β) {H R : ℝ} (hH : 0 < H)

include hn hc hH in
lemma clipped_point_zero (q : SpaceTime 2) :
    Tendsto (fun n => clipped D (N n) (P n) (α n) (β n) H q) atTop (𝓝 0) := by
  by_cases hp : 0 < q.1
  swap
  · simp [clipped,Flat.Probe.phi,hp,min_eq_left hH.le]
  have hh := (hc q hp).const_mul (D.phi q + H)
  rw [mul_zero] at hh
  refine squeeze_zero (fun n => integral_nonneg fun ω => le_min
    (mul_nonneg (phi_nn D hn q) (Profile.flat.full_nonneg _ _)) hH.le) (fun n => ?_) hh
  let X := Profile.flat.full (N n) (α n) (β n) q
  have hm : Measurable X := Profile.flat.full_at q
  have hx : ∀ ω, 0 ≤ X ω := Profile.flat.full_nonneg _
  have hi : Integrable (fun ω => min (X ω) 1) (P n) := by
    refine (integrable_const (1:ℝ)).mono' (hm.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hx ω) zero_le_one)]
    exact min_le_right _ _
  rw [← integral_const_mul]
  refine integral_mono (min_int D hn hH q hm hx) (hi.const_mul _) (fun ω => ?_)
  have hq := phi_nn D hn q
  change min (D.phi q * X ω) H ≤ (D.phi q + H) * min (X ω) 1
  rcases le_total (X ω) 1 with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hH.le) (hx ω))
  rw [min_eq_right h,mul_one]
  exact (min_le_right _ _).trans (le_add_of_nonneg_left hq)

include hn hc hH hN hα h₂ hβ in
theorem clipped_zero :
    Tendsto (fun n => ∫ q, clipped D (N n) (P n) (α n) (β n) H q)
      atTop (𝓝 0) := by
  have hi : Integrable D.phi := by rw [← D.kernel]; exact D.data.o.asTest.int
  have he := tendsto_integral_of_dominated_convergence D.phi
    (F:=fun n => clipped D (N n) (P n) (α n) (β n) H)
    (f:=fun _ => (0:ℝ)) (fun n => (clipped_meas _ _ _ _ _ _).aestronglyMeasurable)
    hi (fun n => ae_of_all _ (clipped_bound D (hN n) (hα n) (h₂ n) (hβ n) hn hH))
    (ae_of_all _ (clipped_point_zero D hn hc hH))
  simpa only [integral_zero] using he

lemma choose_levels {μ t L : ℝ} (ht : 0 < t) (hμ : 0 < μ) (hL : 0 < L) :
    ∃ H R, 0 < H ∧ 0 < R ∧ pastCost H R * L < t * (μ - μ/R * (1+L)) := by
  let R := 2*(1+L)
  have hR : 0 < R := by unfold R; positivity
  have h : μ / R * (1 + L) = μ/2 := by unfold R; field_simp
  have hp : 0 < t * (μ - μ/R * (1+L)) := by rw [h]; exact mul_pos ht (by linarith)
  have hh : Tendsto (fun H : ℝ => pastCost H R * L) atTop (𝓝 0) := by
    simpa only [pastCost,zero_mul] using
      ((tendsto_const_nhds (x:=4*Root.cost R)).div_atTop
        (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).mul_const L
  obtain ⟨H,hH,hu⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (gt_mem_nhds hp))).exists
  exact ⟨H,R,hH,hR,hu⟩

include hn hc hN hα h₂ hβ ht hs hμ in
theorem diverges : Tendsto (fun n => magnitude D (N n) (P n) (α n) (β n)) atTop atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  obtain ⟨L,h⟩ := exists_gt (max 0 b)
  have hL := (le_max_left _ _).trans_lt h
  have hb := (le_max_right _ _).trans_lt h
  obtain ⟨H,R,hH,hR,hc'⟩ := choose_levels D.ht hμ hL
  have hu := clipped_zero hN hα h₂ hβ D hn hc hH
  have hr := hu.add_const (pastCost H R * L)
  rw [zero_add] at hr
  have hl := ((tendsto_const_nhds (x:=mass D)).sub
    ((hs.const_add (mass D/R)).mul_const (1+L))).const_mul D.t
  rw [add_zero] at hl
  have ha := (tendsto_const_nhds (x:=1/H)).rpow (ht.const_sub 2)
    (Or.inl (by positivity : (1:ℝ)/H ≠ 0))
  rw [sub_self,Real.rpow_zero] at ha
  filter_upwards [hr.eventually_lt hl hc',ha.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with n hlt ha'
  have h := balance D (hN n) (hα n) (h₂ n) (hβ n) hn hH hR ha'
  by_contra! hle
  have he := (show magnitude D (N n) (P n) (α n) (β n) < b from hle).trans hb
  have hp := (pastCost_pos hH hR).le
  have hq := D.ht.le
  have hx : 0 ≤ mass D/R + fluctScale (α n) (β n) :=
    add_nonneg (div_nonneg hμ.le hR.le) (fluctScale_pos (hα n) (h₂ n) (hβ n)).le
  refine hlt.not_ge (le_trans ?_ (h.trans ?_)) <;> gcongr

include hn hc hN hα h₂ hβ ht hs hμ in
theorem escape {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (P n).real {ω | |D.fluctuation (N n) (α n) (β n) ω| ≤ r})
      atTop (𝓝 0) := by
  have h := (diverges hN hα h₂ hβ ht hs D hn hμ hc).atTop_div_const (by norm_num : (0:ℝ) < 2)
  have hd := tendsto_atTop_add_const_right _ (-r) h
  simp only [← sub_eq_add_neg] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hd.const_div_atTop (2*r)) (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [h.eventually (eventually_gt_atTop r)] with n hm
  exact Cells.small_ball (hN n) (hα n) (h₂ n) (hβ n) D hn hr hm

end NonlinearEW.Compensator
