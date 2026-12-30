import NonlinearEW.CoupledParam
import NonlinearEW.CoupledBlock

/-! Normal approximation of a linear combination of the driving noise and tested outputs. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledLaw
open NonlinearEW.Positive NonlinearEW.Positive.Normal

variable {ι : Type*} [Fintype ι] {d : ι → Flat.Probe} {c : ι → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N] {X Y R S : Ω → ℝ}
  {t G H U V T H' U' V' α β κ E D L K κ₀ A q ρ : ℝ} {x : Mesh q A D E}
  {B F : ℝ × Plane → ℝ}

lemma compare_row (r : Ready x α β κ L T G ρ K κ₀)
    (hN : SatisfiesMecke N P (intensity 2 α)) (d : ι → Flat.Probe) (c : ι → ℝ)
    (ht : ∀ i, (d i).t ≤ T) {Z : Test 2} (hF : Endpoint T Z.val H V) (hY : Integrable Y P)
    {e : ℝ}
    (hinput : (∫ ω, |restricted hN r.setup hF.control r.tuned.region.horizon.le
      1 (x.cells (2-α)) ω - Y ω| ∂P) ≤ e)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (observed d c N α β ω + Y ω) ∂P) -
      target (Real.sqrt (energyRow d c Z κ (weight (β*L) (2-α) (x.margin (2-α))))) f| ≤
      mixedLoss x G ρ (β*L) T K κ₀ d c H V (2-α) + e := by
  have h₀ := Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c
  have hB := h₀.control
  have hz := (sum_endpoint h₀ hF).control
  have ho := observed_int d c hN r.alpha r.setup.upper r.setup.beta
  have hi := (tuned_centered hN r.setup hB r.tuned).int
  have hj := (restricted_centered hN r.setup hF.control r.tuned.region.horizon.le
    1 (x.cells (2-α))).int
  have hl := sum_cost hf ho hY hi hj (obs_cost r hN d c ht) hinput
  have hn := coupled_normal hN r.setup hB hF.control r.tuned hf
  have hv := coupled_tuned_variance hN r.setup hB hF.control hz r.tuned
  rw [order_one r.tuned.region.lambda r.setup.tau] at hv
  have ht' := tuned_variance hN r.setup hB r.tuned
  have hd := r.tuned.dev_sq hB.energy
  have hr := root_difference (Normal.v_nn P _) (mul_pos (x.dev_pos ..)
    (Real.sqrt_pos_of_pos r.tuned.step)).le
    (show |Normal.v P (fun ω => tunedSum hN r.setup hB r.tuned ω +
      restricted hN r.setup hF.control r.tuned.region.horizon.le 1 (x.cells (2-α)) ω) -
      energyRow d c Z κ (weight (β*L) (2-α) (x.margin (2-α)))| ≤
      (x.dev G ρ (β*L) T K (sliceCap d c) * Real.sqrt (smallScale (2-α)))^2 by
        rw [hv,← energy_form d c hF ht,add_sub_add_right_eq_sub]
        exact ht'.trans hd)
  have he := (target_lip hf _ _).trans (mul_le_mul_of_nonneg_right hr (Stein.m_nonneg _))
  have hu := (abs_sub_le _ _ _).trans (add_le_add hl
    ((abs_sub_le _ _ _).trans (add_le_add hn he)))
  unfold mixedLoss
  rw [add_right_comm _ _ e]
  exact hu
lemma large_horizon {Z : Test 2} (hF : Endpoint T Z.val H V) {S : ℝ} (h : T ≤ S) :
    Endpoint S Z.val H V := by
  refine ⟨hF.meas,fun p hp => hF.support p ?_,hF.size,hF.int,hF.mass⟩
  exact fun e => hp ⟨e.1,e.2.trans_le h⟩

lemma on_future {Z : Test 2} (hF : Endpoint T Z.val H V) : Transport.future Z :=
  fun q hq => hF.support q (fun he => (not_lt.mpr hq) he.1)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom Plane)} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {g : ℝ}
  {Y : (n : ℕ) → Ω n → ℝ}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2)) (hg : g ∈ Ioo 0 critical)
  (hl : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 g))

include hN hb hβ h hg hl in
lemma scheduled (s : Schedule G T 0 1) (hgG : g < G)
    (d : ι → Flat.Probe) (c : ι → ℝ) (ht : ∀ i, (d i).t ≤ T)
    {Z : Test 2} (hF : Endpoint T Z.val H V) (hY : ∀ n, IsIntegral Z (α n) (N n) (P n) (Y n))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hinput : ∀ n, ∀ r : Ready s.mesh (α n) (β n) (α n * β n ^ α n / (2-α n)^2)
      (minimumCap T G / β n) T G s.slack s.K (g/2),
      (∫ ω, |restricted (hN n) r.setup hF.control r.tuned.region.horizon.le 1
        (s.mesh.cells (2-α n)) ω - Y n ω| ∂P n) ≤ e n) :
    TendstoInDistribution (fun n ω => observed d c (N n) (α n) (β n) ω + Y n ω)
      atTop id P (gaussianReal 0 (Coupled.energy g Z d c).toNNReal) := by
  have htau : Tendsto (fun n => 2-α n) atTop (𝓝[>] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.const_sub (2:ℝ),
      Eventually.of_forall fun n => sub_pos.mpr (hb n)⟩
  have hw := (weight_limit (minimumCap T G) s.mesh.Q
    (zero_lt_one.trans_le (minimumCap_one T G))).comp htau
  have hu := energy_limit hg hl hw d c Z (on_future hF)
  have hm := ((mixedLoss_limit s (g/2) H V d c).comp htau).add he
  rw [add_zero] at hm
  refine law_of_lip_bound (fun n =>
    (observed_meas d c (N n) (α n) (β n)).add (hY n).meas) _ hu hm ?_
  intro f hf
  filter_upwards [htau.eventually (s.ready_eventually (half_pos hg.1)),
    hl.eventually (lt_mem_nhds (half_lt_self hg.1)),
    hl.eventually (gt_mem_nhds hgG)] with n hr h₁ h₂
  have hn := sub_pos.mpr (hb n)
  have r := hr (α n) (β n) _ rfl (hβ n)
    (by simpa only [Real.rpow_zero,mul_one] using (le_of_lt h₁)) (le_of_lt h₂)
    (div_mul_cancel₀ _ (by positivity)).symm
  have hv := compare_row r (hN n) d c ht hF (hY n).int (hinput n r) hf
  rw [Schedule.cap_eq (hβ n)] at hv
  exact hv

end NonlinearEW.CoupledLaw
