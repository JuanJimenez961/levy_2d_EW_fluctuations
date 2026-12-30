import NonlinearEW.OrderedStrip

/-!
# Physical form and cost of one retained grid cell

The physical clock relation transfers all retained time and size
constraints to the untrimmed unit block. The deleted terminal strip
provides an incoming gap at least `a * τ`.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (Plane Row retained Strict StrictAt innerGap strictKernel strictKernel_eq
  strict_support withinCell clockRow sizeRow area area_nn sliceSquare Slab Control Setup
  ell smallScale vertical leftTime rightTime segment)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat
variable {α β κ τ M L a b l r s : ℝ}
    {n k i j m J : ℕ} {p u : Path Plane} {F : Path Plane → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α))

def cell (hα : 0 < α) (ha : 0 < a) (β M b l r : ℝ) (n : ℕ) :=
  rawCell α (localCoupling α β a) M b l r n ∘ (zoom hα ha 1).row (n+1)

namespace Strip
variable (h : Strip α β κ M b) {ha : 0 < a}

lemma cell_eq (hl : 0 ≤ l) (hp : cell h.alpha ha β M b l r n p ≠ 0)
    (hu : SameData (n+1) p u) :
    cell h.alpha ha β M b l r n u = blockTerm h.alpha ha β M b 1 1 0 n u := by
  rw [cell,comp_apply,blockTerm,comp_apply,smul_zero]
  exact raw_trim h.upper hl hp (hu.clock_zoom h.alpha ha 1) (hu.size_zoom h.alpha ha 1 _)

lemma retained (hl : 0 ≤ l) (hp : cell h.alpha ha β M b l r n p ≠ 0) :
    blockTerm h.alpha ha β M b 1 1 0 n p ≠ 0 :=
  (h.cell_eq hl hp (SameData.refl _ _)).symm.trans_ne hp

lemma nonneg (ha : 0 < a) (hl : 0 ≤ l) (r : ℝ) (n : ℕ) (p : Path Plane) :
    0 ≤ cell h.alpha ha β M b l r n p := by
  by_cases hh : cell h.alpha ha β M b l r n p = 0
  · exact hh.ge
  rw [h.cell_eq hl hh (SameData.refl _ _)]
  exact block_nonneg ..

lemma interval (ha : 0 < a) (hl : 0 ≤ l) (r : ℝ) (n : ℕ) :
    Inside (n+1) (Prod.fst ⁻¹' Ioo (1-a) (entryTime 1 a 0))
      (cell h.alpha ha β M b l r n) := by
  intro p hp i hi
  simpa [entryTime] using block_clock h.alpha ha h.beta (h.retained hl hp) hi

lemma incoming (hp : cell h.alpha ha β M b l r n p ≠ 0) (he : entryTime 1 a 0 ≤ s) :
    a*(2-α) ≤ s-(p 0).1 := by
  have hx := raw_early (p:=(zoom h.alpha ha 1).row (n+1) p) hp
  rw [(zoom h.alpha ha 1).row_time _ _ (Nat.succ_pos _),zoom_clock,
    div_lt_iff₀ ha,rim] at hx
  simp only [entryTime,zero_add] at he
  linarith

lemma accepted (hat : a ≤ 1) (hl : 0 ≤ l) (hp : cell h.alpha ha β M b l r n p ≠ 0)
    (he : entryTime 1 a 0 ≤ s) :
    Accepted (n+1) (2-α) (1*M) β b s p := by
  intro E hE S
  have hh := h.retained hl hp
  have hs := (normalized_retained (localCoupling_pos α h.beta ha) hh).2
  apply relaxed_accept (c:=elevation (2-α) 1 a) hs _ _ _ S
  · intro i hi
    refine elevation_gap h.pos h.margin ha hat h.slack (hs.upper h.pos h.margin hi)
      (hE _ (Nat.succ_lt_succ hi)) ?_
    rw [zoom_gap _ _ _ hi,lag,mul_div_cancel₀ _ ha.ne']
  · intro i hi
    have hz := (active_mark h.alpha ha h.beta h.cap_pos hat hh hi).1
    rw [zoom_size _ _ _ _ hi,elevation_size h.cap_pos ha zero_lt_one (mul_pos h.beta hz)]
    exact le_rfl
  · refine (elevation_gap h.pos h.margin ha hat h.slack
      ⟨h.pos,h.short.trans (rim_lt _).le⟩ (hE _ (Nat.succ_pos _)) (h.incoming hp he)).trans ?_
    rw [vertical,Real.log_div one_ne_zero h.pos.ne',Real.log_one,zero_sub]
    have hd := h.deep
    unfold smallScale ell at hd
    linarith [h.margin]

theorem square (ha : 0 < a) (hs : Slab 1 l r) (n : ℕ) :
    Square (simplex (intensity 2 α) (n+1) 1) (cell h.alpha ha β M b l r n) := by
  have he : Square (simplex (intensity 2 α) (n+1) ((zoom h.alpha ha 1).clock 1))
      (rawCell α (localCoupling α β a) M b l r n) := by
    rw [zoom_end]
    exact (h.normalized_setup ha).square (early_control h.pos.le) hs le_rfl n
  exact he.pull

end Strip
end Rate
end NonlinearEW.Ordered
