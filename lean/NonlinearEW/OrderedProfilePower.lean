import NonlinearEW.OrderedDelayMoment

/-!
# Transfer of bridge moments to both types of observations

The result for points holds for every nonnegative harmonic entrance
law. The test can be signed, with the weighted integral controlling
the normalization.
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
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}
open Finset
open NonlinearEW.Positive (delta delta_inversion)
variable {H : Env (Fin 2 → ℝ) → ℝ} {u : ℝ≥0∞}
open NonlinearEW.Positive (badBound badRate bridgeConstant)
attribute [local irreducible] response D profileVersion
variable {ρ D₀ : ℝ}
open NonlinearEW.Positive (critical)
variable {τ : ℝ}

lemma BridgeBound.profile_step (h : BridgeBound N P w c T r B)
    (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hr : 1 < r) (ha : s < a) (hq : a < q.1) (hT : q.1 - a ≤ T) :
    (∫⁻ ω, sol heat w a g c (N ω) q ^ r ∂P) ≤ B * g q ^ r := by
  let f := fun v : Fin 2 → ℝ => g (a,v)
  let μ : Measure (Fin 2 → ℝ) := volume.withDensity f
  have hf : Measurable f := hg.measurable.comp (measurable_const.prodMk measurable_id)
  have he (z : ℝ × (Fin 2 → ℝ)) (hz : a < z.1) :
      g z = ∫⁻ v, kprof heat a v z ∂μ := by
    unfold kprof μ
    rw [lintegral_withDensity_eq_lintegral_mul _ hf (measurable_heat_right _ _)]
    refine (hg.lintegral_eq a z.1 z.2 ha hz).symm.trans (lintegral_congr fun v => ?_)
    exact mul_comm _ _
  let F := fun v ω => solK heat w c (N ω) (a,v) q
  have hm : Measurable (uncurry F) :=
    (measurable_solK_kernel heat w measurable_heat hw c N).comp
      (show Measurable (fun u : (Fin 2 → ℝ) × Ω => (((a,u.1),q),u.2)) by fun_prop)
  have hs (ω : Ω) : sol heat w a g c (N ω) q = ∫⁻ v, F v ω ∂μ :=
    sol_from_initial_measure heat w a g measurable_heat hw μ he c (N ω) q hq
  simp_rw [hs]
  rw [he q hq]
  exact moment_integral hm (measurable_heat_right (q.1-a) q.2)
    (fun _ => heat_finite _ _ _) hr (fun v => h a v q hq hT)

theorem BridgeBound.profile (h : BridgeBound N P w c T r B)
    (hw : Measurable w) (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c)
    (hr : 1 < r) (hq : s < q.1) (hT : q.1 - s ≤ T) :
    (∫⁻ ω, sol heat w s g c (N ω) q ^ r ∂P) ≤ B * g q ^ r :=
  delay_moment measurable_heat hw hg.measurable hc (zero_le_one.trans hr.le)
    hq (fun _ ha => h.profile_step hw hg hr ha.1 ha.2 (by linarith [ha.1]))

namespace PowerWindow

theorem profile_moment (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (hg : IsHarmonic heat volume s g) (hq : s < q.1) (hT : q.1 - s ≤ T) (hf : g q ≠ ∞) :
    (∫⁻ ω, ‖full N α β s g q ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (uniformMoment G ρ T) * g q ^ r :=
  full_moment hN hg h.alpha hβ.le (zero_le_one.trans h.exponent.le) hq.le hf
    (physicalCap_pos hβ α ρ) (fun _ hb hL =>
      (h.upper_bound hN hk hG hβ he hb hL).profile (measurable_weightTop _ _) hg
        (massTop_nonneg h.alpha hβ.le hb) h.exponent hq hT)

theorem point_moment (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (ht : 0 < t) (hT : t ≤ T) (m : Profile) (x : Fin 2 → ℝ) :
    (∫⁻ ω, ‖m.full N α β (t,x) ω‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (uniformMoment G ρ T) * m.val (t,x) ^ r :=
  h.profile_moment hN hk hG hβ he m.heatFlow (q:=(t,x)) ht (by simpa using hT)
    (m.finite _ ht.le)

theorem point_relative (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (ht : 0 < t) (hT : t ≤ T) (m : Profile) (x : Fin 2 → ℝ) (hx : m.val (t,x) ≠ 0) :
    (∫⁻ ω, ‖m.full N α β (t,x) ω / m.real (t,x)‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (uniformMoment G ρ T) :=
  normalized_moment hx (m.finite _ ht.le) (zero_le_one.trans h.exponent.le)
    (h.point_moment hN hk hG hβ he ht hT m x)

theorem test_moment (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (ht : 0 < t) (hT : t ≤ T) (m : Profile) (hφ : Measurable φ) :
    (∫⁻ ω, ‖testFull N α β t m.val φ ω‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (uniformMoment G ρ T) * testMass m.val t φ ^ r := by
  let F := fun x ω => ‖φ x * m.full N α β (t,x) ω‖ₑ
  let f := fun x => ‖φ x‖ₑ * m.val (t,x)
  have hm : Measurable (uncurry F) :=
    ((hφ.comp measurable_fst).mul
      (full_slice (N:=N) (t:=t) (α:=α) (β:=β) m.heatFlow.measurable)).eNorm
  have hf : Measurable f :=
    hφ.eNorm.mul (m.heatFlow.measurable.comp (measurable_const.prodMk measurable_id))
  have hr := zero_le_one.trans h.exponent.le
  refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow
    (eNorm_integral_le_lintegral_eNorm _) hr)
    (moment_integral hm hf (fun x => ENNReal.mul_ne_top eNorm_ne_top
      (m.finite (t,x) ht.le)) h.exponent ?_)
  intro x
  simp only [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hr]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr eNorm_ne_top),mul_left_comm]
  exact mul_le_mul' le_rfl (h.point_moment hN hk hG hβ he ht hT m x)

end PowerWindow
end NonlinearEW.Ordered
