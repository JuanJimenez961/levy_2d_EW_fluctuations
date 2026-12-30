import NonlinearEW.OrderedExpRange

/-!
# Exponentially accurate bridge and point approximations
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
open NonlinearEW.Positive (pointConstant spatialConstant pointConstant_pos spatialConstant_pos
  bridgeConstant_pos minimumCap_one fixed_cap_eventually)
variable {v H : ℝ}
variable {X Y : Ω → ℝ} {D U V : ℝ} {err var : ℝ≥0∞}

def powerSize (G ρ T p r D V : ℝ) :=
  (D * firstConstant G T + 2 * (uniformMoment G ρ T * D^r + (1+(V+D^2))))^(1/p)

def expBound (G ρ T α p r D V : ℝ) :=
  ENNReal.ofReal (powerSize G ρ T p r D V * expError (ρ/2) (2-α) p r)

namespace ExpData

theorem interpolate (h : ExpData α β L t T κ G ρ r)
    (hp : 1 < v) (hr : v < r)
    (hx : Measurable X) (hy : Measurable Y) (hy' : MemLp Y 2 P)
    (hd : 0 ≤ D) (hv : 0 ≤ V)
    (he : (∫⁻ ω, ‖Y ω - X ω‖ₑ ∂P) ≤
      ENNReal.ofReal D * ENNReal.ofReal (approximationRate e α κ (β*L) T))
    (hm : (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (uniformMoment G ρ T) * (ENNReal.ofReal D)^r)
    (hs : (∫ ω, Y ω ^ 2 ∂P) ≤ V + D^2) :
    eLpNorm (X-Y) (ENNReal.ofReal v) P ≤ expBound G ρ T α v r D V := by
  have hc := firstConstant_pos h.power.size h.power.horizon
  have hu := uniformMoment_pos G ρ T
  have hr₀ := zero_le_one.trans h.power.exponent.le
  rw [ENNReal.ofReal_rpow_of_nonneg hd hr₀,← ENNReal.ofReal_mul hu.le] at hm
  exact approximant_exp_norm hx hy hy' (by positivity) (by positivity) (by positivity)
    (half_pos h.power.cap) h.region.pos hp hr (h.power.below.trans h.upper).le
    (he.trans (h.first_exp e hd le_rfl)) hm hs

theorem estimate_exp (h : ExpData α β L t T κ G ρ r)
    (hp : 1 < v) (hr : v < r) (hh : Estimate P Y X U err var)
    (hd : 0 ≤ D) (hv : 0 ≤ V) (hu : |U| ≤ D)
    (he : err ≤ ENNReal.ofReal D * ENNReal.ofReal (approximationRate e α κ (β*L) T))
    (hm : (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (uniformMoment G ρ T) * (ENNReal.ofReal D)^r)
    (hs : var ≤ ENNReal.ofReal V) :
    eLpNorm (X-Y) (ENNReal.ofReal v) P ≤ expBound G ρ T α v r D V :=
  h.interpolate hp hr hh.target hh.meas hh.square hd hv
    (hh.error.trans he) hm (hh.second_upper hs hv hu)

theorem bridge_exp (h : ExpData α β L t T κ G ρ r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < v) (hr : v < r) (x y : Fin 2 → ℝ) :
    eLpNorm (ratio N α β 0 y (t,x) - h.bridge hN x y) (ENNReal.ofReal v) P ≤
      expBound G ρ T α v r 1 (bridgeVariance G ρ T) := by
  refine h.estimate_exp (e:=.bridge) hp hr (h.bridge_uniform h.region hN x y)
    zero_le_one (bridgeVariance_pos h.power.size h.power.horizon _).le (by norm_num)
    (by simp) ?_ ?_
  · rw [ENNReal.ofReal_one,ENNReal.one_rpow,mul_one]
    exact h.power.ratio_moment hN h.lambda h.bound h.coupling h.scale y
      (q:=(t,x)) h.pos (by simpa using h.horizon)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.bound
      (bridgeConstant_pos _ _ h.power.horizon).le)

theorem point_exp (h : ExpData α β L t T κ G ρ r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < v) (hr : v < r) (m : Profile) (x : Fin 2 → ℝ) :
    eLpNorm (m.full N α β (t,x) - h.point hN m x) (ENNReal.ofReal v) P ≤
      expBound G ρ T α v r m.size (m.size^2 * (pointConstant G ρ T * G)) := by
  have hc := pointConstant_pos G ρ h.power.horizon
  have hg := h.power.size
  refine h.estimate_exp (e:=.point) hp hr (h.point_uniform h.region hN m x)
    m.nn (by positivity) ?_ (mul_le_mul' (m.bound _ h.pos.le) le_rfl) ?_ ?_
  · rw [abs_of_nonneg (show 0 ≤ m.real (t,x) from ENNReal.toReal_nonneg)]
    exact m.real_le _ h.pos.le
  · exact (h.power.point_moment hN h.lambda h.bound h.coupling h.scale h.pos h.horizon m x).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (m.bound _ h.pos.le)
        (zero_le_one.trans h.power.exponent.le)))
  · rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow m.nn]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h.bound hc.le))

theorem relative_exp (h : ExpData α β L t T κ G ρ r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < v) (hr : v < r) (m : Profile) (x : Fin 2 → ℝ) (hx : m.val (t,x) ≠ 0)
    (hH : 0 ≤ H) (h₂ : (∫ ω, (h.point hN m x ω / m.real (t,x))^2 ∂P) ≤ H) :
    eLpNorm (fun ω => (m.full N α β (t,x) ω - h.point hN m x ω) / m.real (t,x))
      (ENNReal.ofReal v) P ≤ expBound G ρ T α v r 1 H := by
  have hh := h.point_uniform h.region hN m x
  simp_rw [sub_div]
  refine h.interpolate (e:=.point) (X:=fun ω => m.full N α β (t,x) ω / m.real (t,x))
    (Y:=fun ω => h.point hN m x ω / m.real (t,x)) hp hr (hh.target.div_const _)
    (hh.meas.div_const _) ?_ zero_le_one hH ?_ ?_
    (h₂.trans (le_add_of_nonneg_right (sq_nonneg _)))
  · simpa only [div_eq_mul_inv] using hh.square.mul_const (m.real (t,x))⁻¹
  · rw [ENNReal.ofReal_one,one_mul]
    exact normalized_error hx (m.finite _ h.pos.le) hh.error
  · rw [ENNReal.ofReal_one,ENNReal.one_rpow,mul_one]
    exact h.power.point_relative hN h.lambda h.bound h.coupling h.scale h.pos h.horizon m x hx

end ExpData
end NonlinearEW.Ordered
