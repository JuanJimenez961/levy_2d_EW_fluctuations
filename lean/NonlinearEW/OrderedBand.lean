import NonlinearEW.OrderedSpatialBound
import NonlinearEW.PositiveSignedSeries

/-!
# Admissible restrictions on a finite band

The signed comparison estimate is uniform in the lower cutoff. The
time and endpoint factors remain explicit, including for a point source.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}
variable {φ : (Fin d → ℝ) → ℝ}
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
variable {κ G L T : ℝ} {e : Ends}

theorem band_heatData (hg : IsHarmonic heat volume s g) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hL : b ≤ L) :
    HeatData α (weight β b L) s g (mass α β b L) :=
  ⟨measurable_weight _ _ _,hg,mass_nonneg ha hβ hb hL,lintegral_weight ha hβ hb hL,
    fun v => by simp only [weight,indicator]; split <;> finiteness,hf⟩

theorem upper_heatData (hg : IsHarmonic heat volume s g) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) :
    HeatData α (weightTop β b) s g (massTop α β b) :=
  ⟨measurable_weightTop _ _,hg,massTop_nonneg ha hβ hb,lintegral_weightTop ha hβ hb,
    fun v => by simp only [weightTop,indicator]; split <;> finiteness,hf⟩

def errorRate (e : Ends) (α κ M T : ℝ) :=
  16 * badConstant 0 T * κ * M ^ (1-α) * signedFactor e (2-α) T

structure RangeData (α β L t T κ G : ℝ) : Prop where
  lower : 3/2 ≤ α
  upper : α < 2
  coupling : 0 < β
  cap : minimumCap T G ≤ β*L
  pos : 0 < t
  horizon : t ≤ T
  scale : α * β ^ α = κ * (2-α)^2
  bound : κ ≤ G

namespace RangeData

lemma alpha (h : RangeData α β L t T κ G) : 1 < α := by linarith [h.lower]

lemma size (h : RangeData α β L t T κ G) : 0 < β*L :=
  zero_lt_one.trans_le ((NonlinearEW.Positive.minimumCap_one _ _).trans h.cap)

lemma cutoff (h : RangeData α β L t T κ G) : 0 < L := pos_of_mul_pos_right h.size h.coupling.le

lemma lambda (h : RangeData α β L t T κ G) : 0 < κ :=
  pos_of_mul_pos_left (h.scale ▸ mul_pos (zero_lt_one.trans h.alpha)
    (Real.rpow_pos_of_pos h.coupling α)) (sq_nonneg (2-α))

theorem defect_bound (h : RangeData α β L t T κ G)
    (hg : IsHarmonic heat volume 0 g) (hb : 0 ≤ b) (e : Ends) (x : Fin d → ℝ) :
    defect α (weight β b L) 0 g (atomChi e (2-α) (β*L) t β) (t,x) ≤
      g (t,x) * ENNReal.ofReal (errorRate e α κ (β*L) T) :=
  NonlinearEW.Positive.heat_mobius_sum hg h.lower h.upper h.coupling hb h.cap
    h.pos h.horizon h.scale h.bound x e

theorem masked_band (h : RangeData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity d α)) (hg : IsHarmonic heat volume 0 g)
    (hf : ∀ q, 0 ≤ q.1 → g q ≠ ∞) (hb : 0 < b) (hL : b ≤ L) (e : Ends) (x : Fin d → ℝ) :
    (∫⁻ ω, ‖masked α (weight β b L) 0 g (atomChi e (2-α) (β*L) t β) (t,x) (N ω) -
      (sol heat (weight β b L) 0 g (mass α β b L) (N ω) (t,x)).toReal‖ₑ ∂P) ≤
      g (t,x) * ENNReal.ofReal (errorRate e α κ (β*L) T) :=
  ((band_heatData hg hf h.alpha h.coupling.le hb hL).masked_sol_bound hN
    (atomChi_mask _ _ _ _ _) (atomChi_zero _ _ _ _ _ _) (t,x) h.pos.le).trans
      (h.defect_bound hg hb.le e x)

theorem masked_spatial_band (h : RangeData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity d α)) (hg : IsHarmonic heat volume 0 g)
    (hf : ∀ q, 0 ≤ q.1 → g q ≠ ∞) (hb : 0 < b) (hL : b ≤ L)
    (hφ : Measurable φ) (htest : testMass g t φ ≠ ∞) (e : Ends) :
    (∫⁻ ω, ‖maskedSpatial α (weight β b L) 0 g (atomChi e (2-α) (β*L) t β) t φ (N ω) -
      testedSol (weight β b L) 0 g (mass α β b L) t φ (N ω)‖ₑ ∂P) ≤
      testMass g t φ * ENNReal.ofReal (errorRate e α κ (β*L) T) :=
  (band_heatData hg hf h.alpha h.coupling.le hb hL).spatial_bound hN
    (atomChi_mask _ _ _ _ _) (atomChi_zero _ _ _ _ _ _) h.pos.le hφ htest
      ENNReal.ofReal_ne_top (h.defect_bound hg hb.le e)

end RangeData
end NonlinearEW.Ordered
