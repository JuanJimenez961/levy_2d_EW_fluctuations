import NonlinearEW.OrderedExpNorm

/-!
# Exponential error bounds with real initial and test functions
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
variable {m n : Profile} {A A' B' : ℝ≥0∞}

lemma Endpoint.mean_le (h : Endpoint m φ A B) (ht : 0 < t) :
    |∫ x, φ x * m.real (t,x)| ≤ A.toReal := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
  rw [ENNReal.ofReal_toReal h.first,← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono fun x => ?_).trans (h.bound _ ht))
  rw [eNorm_mul,Profile.real,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (m.finite _ ht.le)]

namespace ExpData

theorem spatial_exp (h : ExpData α β L t T κ G ρ r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < v) (hr : v < r) (hm : Endpoint m φ A B) :
    eLpNorm (testFull N α β t m.val φ - h.spatial hN hm.spatial hm.second)
      (ENNReal.ofReal v) P ≤
        expBound G ρ T α v r A.toReal (B.toReal * (spatialConstant G ρ T * G)) := by
  have hc := spatialConstant_pos G ρ h.power.horizon
  have hg := h.power.size
  have hh := h.spatial_uniform h.region hN m hm.spatial hm.second (hm.finite h.pos)
  refine h.estimate_exp (e:=.free) hp hr hh ENNReal.toReal_nonneg (by positivity)
    (hm.mean_le h.pos) ?_ ?_ ?_
  · rw [ENNReal.ofReal_toReal hm.first]
    exact mul_le_mul' (hm.bound _ h.pos) le_rfl
  · rw [ENNReal.ofReal_toReal hm.first]
    exact (h.power.test_moment hN h.lambda h.bound h.coupling h.scale h.pos h.horizon m
      hm.spatial.test).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (hm.bound _ h.pos) (zero_le_one.trans h.power.exponent.le)))
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm.second]
    have hk := h.lambda
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_right (by positivity) (h.region.small.trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_left h.bound hc.le)))

theorem signed_point_exp (h : ExpData α β L t T κ G ρ r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < v) (hr : v < r) (m n : Profile) (x : Fin 2 → ℝ) :
    eLpNorm ((m.full N α β (t,x) - n.full N α β (t,x)) -
        (h.point hN m x - h.point hN n x)) (ENNReal.ofReal v) P ≤
      expBound G ρ T α v r m.size (m.size^2 * (pointConstant G ρ T * G)) +
      expBound G ρ T α v r n.size (n.size^2 * (pointConstant G ρ T * G)) := by
  rw [sub_sub_sub_comm]
  exact (eLpNorm_sub_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le)).trans
    (add_le_add (h.point_exp hN hp hr m x) (h.point_exp hN hp hr n x))

theorem signed_spatial_exp (h : ExpData α β L t T κ G ρ r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < v) (hr : v < r) (hm : Endpoint m φ A B) (hn : Endpoint n φ A' B') :
    eLpNorm (signedField N α β t m n φ -
        (h.spatial hN hm.spatial hm.second - h.spatial hN hn.spatial hn.second))
      (ENNReal.ofReal v) P ≤
        expBound G ρ T α v r A.toReal (B.toReal * (spatialConstant G ρ T * G)) +
        expBound G ρ T α v r A'.toReal (B'.toReal * (spatialConstant G ρ T * G)) := by
  have he := signedField_ae hN h.alpha h.upper h.coupling.le h.pos hm hn
  rw [eLpNorm_congr_ae (he.sub (EventuallyEq.rfl : _ =ᵐ[P]
      h.spatial hN hm.spatial hm.second - h.spatial hN hn.spatial hn.second)),sub_sub_sub_comm]
  exact (eLpNorm_sub_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le)).trans
    (add_le_add (h.spatial_exp hN hp hr hm) (h.spatial_exp hN hp hr hn))

end ExpData
end NonlinearEW.Ordered
