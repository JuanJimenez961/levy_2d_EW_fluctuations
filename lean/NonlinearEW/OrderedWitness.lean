import NonlinearEW.OrderedGaussianRow
import NonlinearEW.OrderedMargin
import NonlinearEW.OrderedPair
import NonlinearEW.OrderedLocal

/-!
# Ordered products of separated blocks

The invariant records the time interval, positive spatial form and
acceptance of all subsets for a product already formed. An earlier
occupied block can be appended in any positive order. No constraint is
placed on how many earlier blocks are skipped.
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

structure Arrangement (α β κ t M K b : ℝ) : Prop where
  alpha : 0 < α
  upper : α < 2
  beta : 0 < β
  strength : 0 < κ
  coupling : α * β ^ α = κ * (2-α)^2
  horizon : 0 < t
  cap : 1 ≤ M
  width : 0 ≤ K
  margin : 0 ≤ b
  slack : Slack (2-α) b t K

lemma Arrangement.cap_pos (h : Arrangement α β κ t M K b) : 0 < M :=
  zero_lt_one.trans_le h.cap

lemma entryTime_lt (ha : 0 < a) (t K : ℝ) : entryTime t a K < t :=
  sub_lt_self _ (mul_pos ha (Real.exp_pos _))

lemma entryTime_ge (ha : 0 < a) (t : ℝ) (hK : 0 ≤ K) :
    t-a ≤ entryTime t a K := by
  exact sub_le_sub_left (mul_le_of_le_one_right ha.le
    (Real.exp_le_one_iff.mpr (by linarith))) _

lemma descending_join (h₁ : descending k t (clockRow (front k p)))
    (h₂ : descending l t (clockRow (back k p)))
    (hs : s ≤ t) (hf : ∀ i < k, s < (front k p i).1)
    (hg : ∀ i < l, (back k p i).1 < s) :
    descending (k+l) t (clockRow p) := by
  have hd : descending l s (clockRow (back k p)) := by
    cases l with
    | zero => trivial
    | succ l => exact ⟨⟨h₂.1.1,hg 0 (Nat.succ_pos _)⟩,h₂.2⟩
  clear h₂
  induction k generalizing p t with
  | zero => simpa only [zero_add,back_zero] using Positive.descending_mono hd hs
  | succ k ih =>
    have hp : p = push (p 0) (rest p) := by funext i; cases i <;> rfl
    rw [hp,front_push] at h₁ hf
    rw [hp,back_push] at hg hd
    rw [Nat.succ_add]
    exact ⟨h₁.1,ih h₁.2 (hf 0 (Nat.succ_pos _)).le
      (fun i hi => hf _ (Nat.succ_lt_succ hi)) hg hd⟩

/-- A single homogeneous term in the expansion of a block product. -/
structure Witness (α β L b t s : ℝ) (x : Plane) (k : ℕ) (F : Path Plane → ℝ) : Prop where
  sq : Square (simplex (intensity 2 α) k t) F
  nonneg : ∀ p, 0 ≤ F p
  late : Inside k (future s) F
  ordered : ∀ p, F p ≠ 0 → descending k t (clockRow p)
  valid : ∀ p, F p ≠ 0 → Accepted k (2-α) (β*L) β b t p
  spatial : SpatialForm t β L x k F

namespace Witness

lemma one (α β L b t s : ℝ) (x : Plane) :
    Witness α β L b t s x 0 (fun _ => 1) := by
  refine ⟨⟨measurable_const,?_⟩,fun _ => zero_le_one,fun _ _ _ hi => by omega,
    fun _ _ => trivial,fun p _ => Accepted.nil _ _ _ _ _ p,SpatialForm.one ..⟩
  rw [simplex_zero]
  exact memLp_const _

lemma weaken (h : Witness α β L b t s x k F) (hr : r ≤ s) :
    Witness α β L b t r x k F :=
  { h with late := h.late.mono (fun _ hz => hr.trans_lt hz) }

theorem append (h : Witness α β (globalCap β M t) b t (entryTime t a K) x k F)
    (A : Arrangement α β κ t M K b) {ha : 0 < a} (hat : a ≤ t)
    (hG : Square (simplex (intensity 2 α) (n+1) t) (blockTerm A.alpha ha β M b K t x n)) :
    Witness α β (globalCap β M t) b t (t-a) x (k+(n+1))
      (concat k F (blockTerm A.alpha ha β M b K t x n)) := by
  let G := blockTerm A.alpha ha β M b K t x n
  have hT := entryTime_lt ha t K
  have hI : Inside (n+1) (Prod.fst ⁻¹' Ioo (t-a) (entryTime t a K)) G :=
    block_interval A.alpha ha A.beta
  have hP : Inside (n+1) (past (entryTime t a K)) G := hI.mono fun _ hz => hz.2
  have hL : Inside (n+1) (future (t-a)) G := hI.mono fun _ hz => hz.1
  refine ⟨h.sq.concat (hG.earlier hP hT.le) h.late hP hT.le,
    fun p => mul_nonneg (h.nonneg _) (block_nonneg ..),
    (h.weaken (entryTime_ge ha t A.width)).late.concat hL,?_,?_,
    h.spatial.append h.nonneg (fun _ hp _ hq => physical_block A.alpha ha A.beta
      A.cap_pos hat hp hq)⟩
  · intro p hp
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hp
    exact descending_join (h.ordered _ hf) (block_descending A.alpha ha A.beta hat hg)
      hT.le (h.late _ hf) (hP _ hg)
  · intro p hp
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hp
    apply (h.valid _ hf).concat
    rw [globalCap_scale A.beta]
    refine block_accepted A.alpha A.upper ha A.beta A.cap_pos hat A.width A.margin A.slack hg ?_
    rw [release]
    split
    · exact hT.le
    next hk =>
      have hi : k-1 < k := by omega
      have he : entryTime t a K < (front k p (k-1)).1 := h.late _ hf _ hi
      simpa only [front,ite_eq_left hi] using he.le

end Witness
end NonlinearEW.Ordered
