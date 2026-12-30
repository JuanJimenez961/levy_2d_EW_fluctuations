import NonlinearEW.OrderedWitnessPair
import NonlinearEW.PositiveBlock

/-!
# The normalized terminal heat factor

On a block of logarithmic length K, the final heat step has elapsed
time at least exp(−K). The integral of its square is exactly K/(4π).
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

lemma rim_nonneg (hK : 0 ≤ K) : 0 ≤ rim K :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))

lemma rim_lt (K : ℝ) : rim K < 1 := sub_lt_self _ (Real.exp_pos _)

lemma rim_slab (hK : 0 ≤ K) : Slab (rim K) 0 (rim K) :=
  ⟨le_rfl,rim_nonneg hK,le_rfl⟩

def endBound (K : ℝ) := (2 * Real.pi * Real.exp (-K))⁻¹
def sliceBound (K : ℝ) := (4 * Real.pi * Real.exp (-K))⁻¹

lemma endBound_pos (K : ℝ) : 0 < endBound K := by unfold endBound; positivity
lemma sliceBound_pos (K : ℝ) : 0 < sliceBound K := by unfold sliceBound; positivity

lemma end_heat_slice (hs : s < 1) (x : Plane) :
    sliceSquare (endHeat x) s = ENNReal.ofReal ((4*Real.pi)⁻¹ * (1-s)⁻¹) := by
  have hh := sub_pos.mpr hs
  simp only [sliceSquare,endHeat,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (heat_ne_top _ _ _)]
  rw [edgeMass_square hh,edgeMass,heatUnit,← ENNReal.ofReal_mul (by positivity)]

theorem end_control (K : ℝ) (x : Plane) :
    Control (rim K) (endHeat x) (endBound K) (sliceBound K) := by
  refine ⟨measurable_endHeat x,(endBound_pos _).le,(sliceBound_pos _).le,?_,?_⟩
  · rintro ⟨s,y⟩ hs
    have hd := sub_pos.mpr (hs.2.trans (rim_lt K))
    have he : Real.exp (-K) ≤ 1-s := by unfold rim at hs; linarith [hs.2]
    have ht := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos) hd
    rw [endHeat,abs_of_nonneg ENNReal.toReal_nonneg,planar_heat hd,
      ENNReal.toReal_ofReal (by positivity)]
    refine (mul_le_of_le_one_right (inv_pos.mpr ht).le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)))).trans ?_
    unfold endBound
    gcongr
  · intro s hs
    have he : Real.exp (-K) ≤ 1-s := by unfold rim at hs; linarith [hs.2]
    rw [end_heat_slice (hs.2.trans (rim_lt _)),sliceBound,← mul_inv]
    gcongr

theorem end_area (hK : 0 ≤ K) (x : Plane) :
    area (endHeat x) 0 (rim K) = K / (4*Real.pi) := by
  have hm := Positive.sliceSquare_meas (measurable_endHeat x)
  have hi : (∫⁻ s in Ioo 0 (rim K), sliceSquare (endHeat x) s) ≠ ∞ :=
    (end_control K x).raw_finite le_rfl le_rfl
  rw [area,← integral_toReal hm.aemeasurable (ae_lt_top hm hi)]
  have he : (∫ s in Ioo 0 (rim K), (sliceSquare (endHeat x) s).toReal) =
      ∫ s in Ioo 0 (rim K), (4*Real.pi)⁻¹ * (1-s)⁻¹ := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hh := sub_pos.mpr (hs.2.trans (rim_lt K))
    dsimp only
    rw [end_heat_slice (hs.2.trans (rim_lt _)),ENNReal.toReal_ofReal (by positivity)]
  rw [he,integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (rim_nonneg hK),
    intervalIntegral.integral_comp_sub_left (fun s => s⁻¹) 1,
    rim,sub_sub_cancel,sub_zero,integral_inv_of_pos (Real.exp_pos _) zero_lt_one,
    Real.log_div one_ne_zero (Real.exp_pos _).ne',Real.log_one,Real.log_exp]
  ring

namespace Arrangement

theorem normalized_setup (h : Arrangement α β κ t M K b) (ha : 0 < a) :
    Setup α (localCoupling α β a) (localLambda α κ a) (M/localCoupling α β a) b := by
  have hb := localCoupling_pos α h.beta ha
  refine ⟨h.alpha.le,h.upper,hb,(localLambda_pos α h.strength ha).le,
    localCoupling_scale h.alpha h.beta h.coupling ha,?_,h.margin⟩
  rw [mul_div_cancel₀ M hb.ne']
  exact h.cap

theorem normalized_square (h : Arrangement α β κ t M K b) (ha : 0 < a)
    (x : Plane) (n : ℕ) :
    Square (simplex (intensity 2 α) (n+1) ((zoom h.alpha ha t).clock t))
      (normalizedTerm α (localCoupling α β a) M b K (spaceScale a • x) n) := by
  rw [zoom_end]
  exact (h.normalized_setup ha).square (end_control K (spaceScale a • x))
    (rim_slab h.width) (rim_lt K).le n

theorem square (h : Arrangement α β κ t M K b) (ha : 0 < a) (x : Plane) (n : ℕ) :
    Square (simplex (intensity 2 α) (n+1) t) (blockTerm h.alpha ha β M b K t x n) :=
  (h.normalized_square ha x n).pull

end Arrangement
end NonlinearEW.Ordered
