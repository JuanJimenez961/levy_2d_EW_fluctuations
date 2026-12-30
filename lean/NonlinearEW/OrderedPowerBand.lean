import NonlinearEW.OrderedPowerResponse
import NonlinearEW.PositiveSelectedHeat

/-!
# Selected-subrow estimate for the mixed terms

Each level has one factor of two per visit from the finite difference,
one from the signed coefficient, and one from the number of selected
subsets.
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

structure PowerBand (α β b L T κ G ρ : ℝ) : Prop where
  region : Region κ (β*L) (2-α) T G ρ
  coupling : 0 < β
  lower : 0 < b
  interval : b ≤ L
  scale : α * β ^ α = κ * (2-α)^2

def bridgeF (α β b L t : ℝ) (x y : Fin 2 → ℝ) (r R : ℝ) :=
  powerTest (heat t x y) r R
    (profileVersion α (weight β b L) 0 (kprof heat 0 y) (mass α β b L) (t,x))

def bridgeX (α β b L t : ℝ) (x y : Fin 2 → ℝ) (m : Env (Fin 2 → ℝ)) :=
  profileVersion α (weight β b L) 0 (kprof heat 0 y) (mass α β b L) (t,x) m / (heat t x y).toReal

def bridgeY (α β b L t : ℝ) (x y : Fin 2 → ℝ) (m : Env (Fin 2 → ℝ)) :=
  masked α (weight β b L) 0 (kprof heat 0 y) (atomChi .bridge (2-α) (β*L) t β)
    (t,x) m / (heat t x y).toReal

lemma bridgeF_eq (m : Env (Fin 2 → ℝ)) :
    bridgeF α β b L t x y r R m = min ((bridgeX α β b L t x y m) ^ (r-1)) R := rfl

lemma bridgeX_nonneg (m : Env (Fin 2 → ℝ)) :
    0 ≤ bridgeX α β b L t x y m := by
  unfold bridgeX profileVersion
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma bridgeF_bound (hR : 0 ≤ R) (m : Env (Fin 2 → ℝ)) :
    |bridgeF α β b L t x y r R m| ≤ R := by
  rw [bridgeF_eq,abs_of_nonneg (le_min (Real.rpow_nonneg (bridgeX_nonneg m) _) hR)]
  exact min_le_right _ _

lemma bridgeF_meas : Measurable (bridgeF α β b L t x y r R) := by
  apply powerTest_meas
  exact (measurable_profileVersion α (measurable_weight β b L) 0 (mass α β b L)
    (g:=kprof heat 0 y) (isHarmonic_heat 0 y).measurable).comp
      (measurable_const.prodMk measurable_id)

namespace PowerBand

lemma alpha (h : PowerBand α β b L T κ G ρ) : 1 < α := by linarith [h.region.small]

lemma upper (h : PowerBand α β b L T κ G ρ) : α < 2 := by linarith [h.region.pos]

lemma data (h : PowerBand α β b L T κ G ρ) (y : Fin 2 → ℝ) :
    HeatData α (weight β b L) 0 (kprof heat 0 y) (mass α β b L) :=
  band_heatData (isHarmonic_heat _ _) (fun _ _ => heat_finite _ _ _)
    h.alpha h.coupling.le h.lower h.interval

lemma mixed_power (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hX : BridgeBound N P (weight β b L) (mass α β b L) T r B) (hb : 1 ≤ B)
    (hr : 1 < r) (ha : r < α) (hR : 0 ≤ R)
    (ht : 0 < t) (hT : t ≤ T) (x y : Fin 2 → ℝ) (hn : 0 < n) :
    ‖mixedTerm N P α (weight β b L) 0 (kprof heat 0 y) (mass α β b L)
        (bridgeF α β b L t x y r R) (atomChi .bridge (2-α) (β*L) t β) n (t,x)‖ₑ ≤
      heat t x y * B * ((8*B) ^ n *
        ENNReal.ofReal (badBound .bridge n α κ (β*L) T (r-1))) := by
  let χ := atomChi .bridge (2-α) (β*L) t β (X:=Fin 2 → ℝ)
  let K := fun i => heatProduct (weight β b L) 0 (kprof heat 0 y) i (t,x)
  let A := fun (J : Finset ℕ) (p : Path (Fin 2 → ℝ)) => K n p *
    (‖mobius χ n p‖ₑ * (K J.card (subrow n p (bits J)) / heat t x y) ^ (r-1))
  have hk (i : ℕ) : Measurable (K i) :=
    (measurable_heatProduct (measurable_weight β b L) (g:=kprof heat 0 y)
      (isHarmonic_heat 0 y).measurable 0 i).comp (measurable_const.prodMk measurable_id)
  have hm (J : Finset ℕ) : Measurable (A J) :=
    (hk n).mul (((atomChi_mask _ _ _ _ _).measurable_mobius n).eNorm.mul
      ((((hk J.card).comp (NonlinearEW.Positive.measurable_subrow n (bits J) measurable_id)).div_const
        _).pow_const _))
  let μ := simplex (intensity 2 α) n t
  let S := (range n).powerset
  let d := ENNReal.ofReal (badBound .bridge n α κ (β*L) T (r-1))
  have hs : (∫⁻ p, ∑ J ∈ S, A J p ∂μ) ≤ 2^n * (heat t x y * (2^n * d)) := by
    rw [lintegral_finsetSum S (fun J _ => hm J)]
    calc
      _ ≤ ∑ _J ∈ S, heat t x y * (2^n * d) := by
        refine sum_le_sum fun J hJ => ?_
        exact NonlinearEW.Positive.heat_mobius_selected (by linarith : 1+(r-1) < α)
          h.upper (sub_nonneg.mpr hr.le) h.coupling h.lower.le h.region.cap ht hT h.scale
          hn (mem_powerset.mp hJ) x y
      _ = _ := by simp [S]
  have he : ‖mixedTerm N P α (weight β b L) 0 (kprof heat 0 y) (mass α β b L)
      (bridgeF α β b L t x y r R) χ n (t,x)‖ₑ ≤
      2^n * B^(n+1) * ∫⁻ p, ∑ J ∈ S, A J p ∂μ := by
    rw [mixedTerm,integral_raw_eq (s:=0) (t:=t) (fun p hp => by
      rw [response_off (t,x) hp,mul_zero])]
    have hm' : Measurable (fun p => ∑ J ∈ S, A J p) := Finset.measurable_sum _ fun J _ => hm J
    rw [← lintegral_const_mul _ hm']
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun p => ?_)
    rw [eNorm_mul]
    refine (mul_le_mul' le_rfl (hX.power_response hN (h.data y) hr (ha.trans h.upper).le hb hR
      (q:=(t,x)) ht (by simpa using hT) (heat_ne_zero ht x y) (heat_finite t x y) n p)).trans
      (le_of_eq ?_)
    simp only [A,K,S,mul_sum]
    exact sum_congr rfl fun J _ => by ring
  refine (he.trans (mul_le_mul' le_rfl hs)).trans (le_of_eq ?_)
  rw [show (8:ℝ≥0∞) = 2*2*2 by norm_num,mul_pow,mul_pow,mul_pow,pow_succ B]
  unfold d
  ring

end PowerBand
end NonlinearEW.Ordered
