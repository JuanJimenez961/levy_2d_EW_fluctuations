import NonlinearEW.OrderedEndFactor

/-!
# A strict block evaluated on the original Poisson space

The finite sum can be computed in normalized coordinates. Each
homogeneous summand is also the corresponding physical compensated
integral almost surely. In particular, the original disjoint Poisson
restrictions determine the blocks.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive (Row clockRow placeRow sizeRow traceRow descending visitWeight
  strictKernel strictKernel_meas strictKernel_eq strict_support retained
  innerHeat innerProduct innerProduct_finite measurable_heat_at sliceSquare Strict StrictAt
  innerGap vertical)
variable {u v : Row} {r s H : ℝ}
open NonlinearEW.Positive (Bits picked incoming cost pinned height marginPath coords
  lengths lengths_inner checkPath marks rowLaw row_ae marks_ae atomChi)
variable {E : Row} {S : Bits}
open NonlinearEW.Positive (paste nonePicked row_step heatUnit planar_symm planar_heat
  heat_square halfHeat measurable_traceRow measurable_row_rest)
variable {w : ℕ → Plane} {σ d e : ℝ}
variable {F G : Path Plane → ℝ} {m : ℕ}
open NonlinearEW.Positive (Setup Control Slab area strictMass totalMass fixedUpper fromLog)
open NonlinearEW.Positive.Normal (Centered)
variable (h : Arrangement α β κ t M K b)
  (hN : SatisfiesMecke N P (intensity 2 α))

theorem ClockMap.variable_at {A : ClockMap (intensity 2 α)}
    (hN : SatisfiesMecke N P (intensity 2 α)) (he : A.clock t = r)
    (h₁ : Square (simplex (intensity 2 α) k r) F)
    (h₂ : Square (simplex (intensity 2 α) k t) (F ∘ A.row k)) :
    ⇑(h₁.variableL2 (A.mecke hN)) =ᵐ[P] ⇑(h₂.variableL2 hN) := by
  subst r
  exact h₁.variable_pull hN

namespace Arrangement

def layer (ha : 0 < a) (x : Plane) (n : ℕ) :=
  Positive.term ((zoom h.alpha ha t).mecke hN) (h.normalized_setup ha)
    (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le n

def patch (ha : 0 < a) (x : Plane) (m : ℕ) :=
  Positive.block ((zoom h.alpha ha t).mecke hN) (h.normalized_setup ha)
    (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le m

lemma layer_ae (ha : 0 < a) (x : Plane) (n : ℕ) :
    h.layer hN ha x n =ᵐ[P] ⇑((h.square ha x n).variableL2 hN) := by
  unfold layer Positive.term
  exact ClockMap.variable_at hN (zoom_end h.alpha ha t)
    ((h.normalized_setup ha).square (end_control K (spaceScale a • x))
      (rim_slab h.width) (rim_lt K).le n)
    (h.square ha x n)

lemma layer_centered (ha : 0 < a) (x : Plane) (n : ℕ) : Centered P (h.layer hN ha x n) :=
  Positive.term_centered ((zoom h.alpha ha t).mecke hN) (h.normalized_setup ha)
    (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le n

lemma patch_centered (ha : 0 < a) (x : Plane) (m : ℕ) : Centered P (h.patch hN ha x m) :=
  Positive.block_centered ((zoom h.alpha ha t).mecke hN) (h.normalized_setup ha)
    (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le m

lemma patch_sum (ha : 0 < a) (x : Plane) (m : ℕ) (ω : Ω) :
    h.patch hN ha x m ω = ∑ i ∈ Finset.range m, h.layer hN ha x i ω := rfl

lemma layer_local (ha : 0 < a) (x : Plane) (n : ℕ) :
    Determined N P (Prod.fst ⁻¹' Ioo (t-a) (entryTime t a K)) (h.layer hN ha x n) :=
  ((h.square ha x n).determined hN (block_interval h.alpha ha h.beta)).congr
    (h.layer_ae hN ha x n).symm

lemma patch_local (ha : 0 < a) (x : Plane) (m : ℕ) :
    Determined N P (Prod.fst ⁻¹' Ioo (t-a) (entryTime t a K)) (h.patch hN ha x m) := by
  simp_rw [show h.patch hN ha x m = fun ω => ∑ i ∈ Finset.range m, h.layer hN ha x i ω from rfl]
  exact Determined.sum fun i _ => h.layer_local hN ha x i

lemma patch_variance (ha : 0 < a) (x : Plane) (m : ℕ) :
    Positive.Normal.v P (h.patch hN ha x m) =
      ∑ i ∈ Finset.range m, Positive.Normal.v P (h.layer hN ha x i) :=
  Positive.block_v ((zoom h.alpha ha t).mecke hN) (h.normalized_setup ha)
    (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le m

theorem patch_bounds (ha : 0 < a) (x : Plane) (m : ℕ) :
    (K/(4*Real.pi) - sliceBound K * (m*fromLog (2-α) 1 b)) *
        totalMass m (localLambda α κ a) M (2-α) b ≤ Positive.Normal.v P (h.patch hN ha x m) ∧
      Positive.Normal.v P (h.patch hN ha x m) ≤
        K/(4*Real.pi) * totalMass m (localLambda α κ a) M (2-α) b := by
  have ht := Positive.block_variance_bounds ((zoom h.alpha ha t).mecke hN)
    (h.normalized_setup ha) (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le m
  rw [end_area h.width,mul_div_cancel₀ M (localCoupling_pos α h.beta ha).ne'] at ht
  exact ht

theorem patch_fourth (ha : 0 < a) (x : Plane) (m : ℕ) :
    Positive.Normal.q P (h.patch hN ha x m) ≤ 1920^m * Positive.Normal.v P (h.patch hN ha x m) *
      (Positive.Normal.v P (h.patch hN ha x m) +
        fixedUpper (localLambda α κ a) M (2-α) b (endBound K) m) := by
  have ht := Positive.block_fourth ((zoom h.alpha ha t).mecke hN)
    (h.normalized_setup ha) (end_control K (spaceScale a • x)) (rim_slab h.width) (rim_lt K).le m
  rw [mul_div_cancel₀ M (localCoupling_pos α h.beta ha).ne'] at ht
  exact ht

end Arrangement
end NonlinearEW.Ordered
