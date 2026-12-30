import NonlinearEW.PositiveSample

/-!
# Uniform rates for one observation
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}


theorem Ready.sample (r : Ready x α β κ L T G ρ K c₀) (a : Datum T H V) :
    Ordered.AdmissibleData α β L (a.t-a.r) T κ G :=
  prepare_data r.setup r.tuned.region r.cap a.duration a.within

def sampleCost (G ρ T D c₀ H V : ℝ) :=
  2 * (H*V * testConstant T) + scaleCost c₀ D * absLevel T G ρ (H^2 * (H*V))

theorem sampleCost_nn (hD : 0 ≤ D) (hT : 0 < T) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (G ρ c₀ : ℝ) : 0 ≤ sampleCost G ρ T D c₀ H V := by
  have := testConstant_pos hT
  have := scaleCost_pos hD c₀
  have := absLevel_pos T G ρ (H^2 * (H*V))
  unfold sampleCost
  positivity

namespace Datum
variable (a : Datum T H V)

def Xscaled (N : Kernel Ω (Atom Plane)) (α β : ℝ) (ω : Ω) :=
  (a.X N α β ω - a.expected) / White.fluctScale α β

def Yscaled (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) (ω : Ω) :=
  (√(κ*(2-α)))⁻¹ * (a.Y hN w ω - a.expected)

theorem Xscaled_int (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    Integrable (a.Xscaled N α β) P :=
  ((a.X_int hN ha ha' hβ).sub (integrable_const _)).div_const _

theorem Yscaled_mem (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) : MemLp (a.Yscaled hN w) 2 P :=
  ((a.Y_mem hN w).sub (memLp_const _)).const_mul _

theorem Yscaled_upper (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Normal.v P (a.Yscaled hN (r.sample a)) ≤ T * ceilingCoeff G ρ * (H^2*(H*V)) := by
  have w := r.tuned.region
  have h := r.setup
  have hw := r.sample a
  have hv := (a.second hw).variance hN
  have hh := free_kernel_sum a.ends h.lower h.upper h.beta le_rfl h.cap_pos
    a.duration a.within h.coupling h.strength w.inside w.denominator
  have ht := w.horizon
  have hτ := h.tau
  have hk := w.lambda
  have hu := a.endpoint.control.energy
  have hc := enlargedC_nonneg w.inside w.denominator
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal (by positivity)] at he
  unfold Yscaled
  rw [v_scale,inv_pow,Real.sq_sqrt (by positivity)]
  change _ * (∫ ω, ((a.second hw).value hN ω - a.family (2-α) β L 0 0)^2 ∂P) ≤ _
  rw [hv]
  simp_rw [← a.local_energy hw]
  refine (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (κ*(2-α))⁻¹ by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w.unrestricted_ceiling ht.le) hu)
  unfold unrestrictedCoeff
  field_simp

theorem Yscaled_abs (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    (∫ ω, |a.Yscaled hN (r.sample a) ω| ∂P) ≤ absLevel T G ρ (H^2 * (H*V)) := by
  refine integrable_abs_from_v (a.Yscaled_mem hN (r.sample a)) (absLevel_pos ..)
    ((a.Yscaled_upper hN r).trans ?_)
  have hn := mul_nonneg (mul_nonneg r.tuned.region.horizon.le (ceilingCoeff_pos G ρ).le)
    a.endpoint.control.energy
  unfold absLevel
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (T * ceilingCoeff G ρ * (H^2*(H*V)))]

theorem first_error (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    (∫ ω, |a.Xscaled N α β ω - a.Yscaled hN (r.sample a) ω| ∂P) ≤
      sampleCost G ρ T D c₀ H V * smallScale (2-α) := by
  have w := r.tuned.region
  have h := r.setup
  have hw := r.sample a
  have he := h.scale_bound w x.d r.tuned.lower r.tuned.power r.tuned.log r.scale
  have hu := (mul_le_mul_of_nonneg_right w.bound h.tau.le).trans r.scale.1
  have hx := (a.X_int hN hw.alpha h.upper h.beta.le).sub (integrable_const a.expected)
  have hy := ((a.Y_mem hN hw).integrable (by norm_num)).sub (integrable_const a.expected)
  have hc := a.cost hN hw
  have hA := mul_nonneg a.H_nn a.V_nn
  have hh := rescale_l1 hx hy (show scaleRatio κ α β =
      Real.sqrt (κ*(2-α)) / White.fluctScale α β from rfl)
    (Real.sqrt_pos_of_pos (mul_pos w.lambda h.tau)) he.1 he.2
    (by simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using hc)
    (scale_first w.horizon hA w.lambda h.tau hu) (a.Yscaled_abs hN r)
  refine hh.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (smallScale_ge h.tau.le r.tuned.log)
    (mul_nonneg hA (testConstant_pos w.horizon).le)
  unfold sampleCost
  linarith

theorem second_error (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Normal.v P (fun ω => a.Yscaled hN (r.sample a) ω -
      scaled hN r.setup a.endpoint.control r.tuned.region ω) ≤
        x.travel G ρ (β*L) T K H V * smallScale (2-α) := by
  have hw := r.sample a
  have h := r.setup
  have w := r.tuned.region
  have hf := a.second hw
  have hg := h.free_family a.endpoint.control w
  have he := difference_energy hN hf.summable hg.summable
    (F := a.fullKernel (2-α) β L) (G := freeKernel (2-α) β L T a.factor)
    hf.orders_ae hg.orders_ae
  have hk := w.lambda
  have ht := h.tau
  have hp := r.tuned.step
  have hu := x.travel_nn r.tuned.tail.constant.le w.horizon.le a.H_nn a.V_nn G ρ (β*L)
  have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top (a.fullKernel_rate h r.tuned)
  rw [ENNReal.toReal_ofReal (by positivity),← he] at hz
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_left hz (sq_nonneg ((√(κ*(2-α)))⁻¹))) ?_)
  · rw [← v_scale]
    simp only [Yscaled,Y,Ordered.SecondSeries.value,family,add_sub_cancel_left,scaled,← mul_sub]
    rfl
  · rw [inv_pow,Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp

end Datum
end NonlinearEW.Positive
