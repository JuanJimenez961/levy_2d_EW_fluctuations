import NonlinearEW.OrderedStripPair

/-!
# Mixed moment lower bound for the grid-refined block product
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
namespace Strip
attribute [local irreducible] cell blockTerm
variable (h : Strip α β κ M b)
open NonlinearEW.White (Profile)
open NonlinearEW.Positive (Region)
variable (m C : ℕ) [NeZero C]
attribute [local irreducible] piece pack group row

theorem pairing (hY : SecondSeries (intensity 2 α) 1
    (flatKernel α β (globalCap β M 1) 1 0)) (J : ℕ)
    (w : Witness α β (globalCap β M 1) b 1 (cutAt 1 0 J) 0 k F) :
    passRate (2-α) b ^ (k+1) * v P (w.sq.variableL2 hN) *
      vProduct P (h.row hN m C) (passRate (2-α) b ^ m) J ≤
      ∫ ω, w.sq.variableL2 hN ω * productOf (h.row hN m C) J ω * hY.value hN ω ∂P := by
  induction J generalizing k F with
  | zero =>
    simp only [vProduct,Finset.range_zero,Finset.prod_empty,mul_one,productOf_zero]
    exact w.pairing zero_le_one hY hN
  | succ J ih =>
    have ha := scaleAt_pos zero_lt_one 0 J
    have hat := scaleAt_le zero_lt_one (show (0:ℝ) ≤ 0 from le_rfl) J
    have wp : Witness α β (globalCap β M 1) b 1
        (entryTime 1 (scaleAt 1 0 J) 0) 0 k F := by rwa [← cutAt_step]
    have wm := w.weaken (cutAt_mono zero_lt_one le_rfl (Nat.le_succ J))
    let d := passRate (2-α) b
    have hd : 0 ≤ d := (passRate_pos ..).le
    let c := vProduct P (h.row hN m C) (d^m) J
    have hc : 0 ≤ c := vProduct_nonneg P _ (pow_nonneg hd m) J
    rw [productOf_succ,vProduct,Finset.prod_range_succ,← mul_assoc]
    refine PairLower.step ?_ (h.product_integrable hN m C (hY.value_memLp hN) wm) (ih wm)
    rw [show h.row hN m C J = h.group hN ha m C from by unfold row; rfl]
    refine PairLower.sum (h.group_sum hN ha m C) (h.group_v hN ha m C) ?_
    intro i _
    refine PairLower.sum (h.pack_sum hN ha m i) (h.pack_v hN ha m i) ?_
    intro n hn
    have hs := segment zero_le_one i
    have wa := h.extend wp ha hat hs n
    have he : (fun ω => wa.sq.variableL2 hN ω * productOf (h.row hN m C) J ω *
        hY.value hN ω) =ᵐ[P]
        fun ω => w.sq.variableL2 hN ω * h.piece hN ha hs n ω *
          productOf (h.row hN m C) J ω * hY.value hN ω :=
      ((h.extend_ae hN wp ha hat hs n).mul EventuallyEq.rfl).mul EventuallyEq.rfl
    refine ⟨(h.product_integrable hN m C (hY.value_memLp hN) wa).congr he,?_⟩
    rw [← integral_congr_ae he]
    refine le_trans ?_ (ih wa)
    rw [h.extend_second hN wp ha hat hs n,show k+(n+1)+1 = k+1+(n+1) by omega,
      pow_add _ (k+1) (n+1)]
    change d^(k+1) * v P (w.sq.variableL2 hN) * c * (d^m * v P (h.piece hN ha hs n)) ≤
      d^(k+1) * d^(n+1) * (v P (w.sq.variableL2 hN) * v P (h.piece hN ha hs n)) * c
    have hv := v_nn P (w.sq.variableL2 hN)
    have hu := v_nn P (h.piece hN ha hs n)
    have hp : d^m ≤ d^(n+1) :=
      pow_le_pow_of_le_one hd (passRate_le ..) (Finset.mem_range.mp hn)
    exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ d^(k+1) *
      v P (w.sq.variableL2 hN) * c * v P (h.piece hN ha hs n) by positivity)).trans_eq
        (by ring) |>.trans' (le_of_eq (by ring))

theorem cross (hY : SecondSeries (intensity 2 α) 1
    (flatKernel α β (globalCap β M 1) 1 0)) (J : ℕ) :
    passRate (2-α) b * vProduct P (h.row hN m C) (passRate (2-α) b ^ m) J ≤
      ∫ ω, productOf (h.row hN m C) J ω * hY.value hN ω ∂P := by
  let w := Witness.one α β (globalCap β M 1) b 1 (cutAt 1 0 J) 0
  have he : v P (w.sq.variableL2 hN) = 1 := by
    rw [v,w.sq.variance]
    simp
  have hx := h.pairing hN m C hY J w
  rw [he,mul_one,pow_one] at hx
  refine hx.trans_eq (integral_congr_ae ?_)
  filter_upwards [w.sq.zero_ae hN] with ω hω
  simp only [hω,one_mul]

theorem compare {G ρ : ℝ} (hd : AdmissibleData α β (globalCap β M 1) 1 1 κ G)
    (hr : Region κ M (2-α) 1 G ρ) (J : ℕ) :
    v P (fun ω => hd.point hN Profile.flat 0 ω - productOf (h.row hN m C) J ω) ≤
      secondError κ M (2-α) 1 G ρ +
        vProduct P (h.row hN m C) 1 J -
        2 * (passRate (2-α) b * vProduct P (h.row hN m C) (passRate (2-α) b ^ m) J) := by
  have he : Region κ (β * globalCap β M 1) (2-α) 1 G ρ := by
    rw [globalCap_scale h.beta,one_mul]
    exact hr
  have h₂ := hd.point_fixed he hN 0
  rw [globalCap_scale h.beta,one_mul] at h₂
  have hp := indep_product (h.row_centered hN m C) (h.independent hN m C) J
  have hy := hd.pointSeries Profile.flat 0
  have hl : MemLp (hd.point hN Profile.flat 0) 2 P := hy.value_memLp hN
  rw [sub_square hp.1 hl,hp.2]
  exact sub_le_sub (add_le_add h₂ le_rfl) (mul_le_mul_of_nonneg_left
    (h.cross hN m C hy J) (by norm_num))

end Strip
end Rate
end NonlinearEW.Ordered
