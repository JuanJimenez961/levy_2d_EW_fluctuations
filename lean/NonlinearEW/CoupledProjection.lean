import NonlinearEW.CoupledPhase
import NonlinearEW.CoupledComparison
import NonlinearEW.CoupledFirst

/-! The mixed characteristic function of a linear combination of solution probes and a signed noise integral. -/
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

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom Plane)} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {g : ℝ}
  {Y : (n : ℕ) → Ω n → ℝ}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2)) (hg : g ∈ Ioo 0 critical)
  (hl : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 g))

include hN ha hb hβ h hg hl in
theorem compact_projection (d : ι → Flat.Probe) (c : ι → ℝ) {Z : Test 2}
    (hF : Endpoint T Z.val H V) (hY : ∀ n, IsIntegral Z (α n) (N n) (P n) (Y n)) :
    TendstoInDistribution (fun n ω => observed d c (N n) (α n) (β n) ω + Y n ω)
      atTop id P (gaussianReal 0 (Coupled.energy g Z d c).toNNReal) := by
  obtain ⟨T₀,ht₀,ht⟩ := common_horizon d
  have ht' i := (ht i).trans (le_max_right T T₀)
  have hF' := large_horizon hF (le_max_left T T₀)
  obtain ⟨G,hgG,hG⟩ := exists_between hg.2
  obtain ⟨s⟩ := schedule_exists (show G ∈ Ioo 0 critical from ⟨hg.1.trans hgG,hG⟩)
    (ht₀.trans_le (le_max_right T T₀)) le_rfl zero_lt_one
  have he := CoupledFirst.loss_limit Z s ha hb hβ
    (K := fun n => α n * β n ^ α n / (2-α n)^2)
    (fun n => (div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr (hb n)).ne')).symm) h hl hg.1
  refine scheduled hN hb hβ h hg hl s hgG d c ht' hF' hY he ?_
  intro n r
  exact CoupledFirst.l1_bound (hN n) r.setup (ha n) hF'.control
    r.tuned.region.horizon.le (ae_of_all _ hF'.support) (hY n) _

include hN ha hb hβ h hg hl in
theorem project (d : ι → Flat.Probe) (c : ι → ℝ) {Z : Test 2}
    (hZ : Transport.future Z) (hY : ∀ n, IsIntegral Z (α n) (N n) (P n) (Y n)) :
    TendstoInDistribution (fun n ω => observed d c (N n) (α n) (β n) ω + Y n ω)
      atTop id P (gaussianReal 0 (Coupled.energy g Z d c).toNNReal) := by
  choose X hX _ using fun k n => exists_integral (truncated Z k) (hN n) (ha n) (hb n)
  let F := fun n => observed d c (N n) (α n) (β n)
  have hF (n : ℕ) : Measurable (F n) := observed_meas d c _ _ _
  apply TendstoInDistribution.of_tendsto_charFun
    (fun n => ((hF n).add (hY n).meas).aemeasurable) aemeasurable_id
  intro u
  rw [Measure.map_id]
  have h₀ : Tendsto (fun k => charFun
      (gaussianReal 0 (Coupled.addTest (truncated Z k) Z.opposite).variance) u)
      atTop (𝓝 1) := by
    have he := gaussian_continuous u (truncated_variance Z hZ)
    simpa only [Real.toNNReal_coe,Real.toNNReal_zero,
      show charFun (gaussianReal 0 0) u = 1 by simp] using he
  refine transfer
    (χ' := fun k n => charFun ((P n).map (fun ω => F n ω + X k n ω)) u)
    (ψ := fun k n => charFun ((P n).map (fun ω => X k n ω - Y n ω)) u)
    (gaussian_continuous u (truncated_energy Z hZ g d c)) h₀ ?_ ?_ ?_
  · intro k
    have hlaw := (compact_projection hN ha hb hβ h hg hl d c (truncated_endpoint Z k)
      (hX k)).tendsto_charFun u
    rw [Measure.map_id] at hlaw
    exact hlaw
  · intro k
    have hlaw := (gaussian_limit (Coupled.addTest (truncated Z k) Z.opposite) hN ha hb h
      (X := fun n ω => X k n ω - Y n ω)
      (fun n => sub_integrals (hN n) (ha n) (hX k n) (hY n))).tendsto_charFun u
    rw [Measure.map_id] at hlaw
    exact hlaw
  · exact fun k n _ => change_input u (hF n) (hX k n).meas (hY n).meas

end NonlinearEW.CoupledLaw
