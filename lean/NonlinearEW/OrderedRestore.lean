import NonlinearEW.OrderedPicardBound

/-!
# Restoring marks above the physical cap

The Mecke inequality on the complementary mark set is applied to the
random finite-band background. The resulting smallness criterion
depends on the large-mark moment, with no lower-cutoff dependence.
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
attribute [local irreducible] BK

def tailMoment (α β L r : ℝ) := α * β ^ r * L ^ (r-α) / (α-r)

lemma tailMoment_nonneg (ha : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hr : r < α) :
    0 ≤ tailMoment α β L r := by
  have hh := sub_pos.mpr hr
  unfold tailMoment
  positivity

lemma tailMoment_eq (ha : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hr : 0 < r) (ha' : r < α) :
    (∫⁻ z in Set.Ioi L, weightAll β z ^ r ∂levyMeasure α) = ENNReal.ofReal (tailMoment α β L r) := by
  refine Eq.trans ?_ (lintegral_weightTop_rpow_band_zero (a:=fun _ => L) ha hβ
    (fun _ => hL) hr ha')
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  unfold weightTop weightAll
  rw [Set.indicator_of_mem (show z ∈ Set.Ioi (0:ℝ) from hL.trans hz)]

lemma tailMoment_scale (hβ : 0 < β) (hL : 0 < L) (he : α*β^α = κ*(2-α)^2) (r : ℝ) :
    tailMoment α β L r = κ * (2-α)^2 * (β*L)^(r-α) / (α-r) := by
  rw [tailMoment,← he,Real.mul_rpow hβ.le hL.le]
  have hh : β^α * β^(r-α) = β^r := by rw [← Real.rpow_add hβ,add_sub_cancel]
  rw [← hh]
  ring

theorem BridgeBound.restore (h : BridgeBound N P (weight β b L) (mass α β b L) T r B)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (hb : 0 < b) (hL : b ≤ L)
    (hr : 1 < r) (hr' : r < α) (hB : B ≠ ∞)
    (hK : ENNReal.ofReal (tailMoment α β L r) * (2*B) * ENNReal.ofReal (bridgeCost T r) ≤ 1) :
    BridgeBound N P (weightTop β b) (massTop α β b) T r (2*B) := by
  intro s y q hq hT
  have hL' := hb.trans_le hL
  have hA : MeasurableSet (markSet (X:=Fin 2 → ℝ) (Set.Ioc b L)) :=
    measurableSet_markSet measurableSet_Ioc
  have hC : (∫⁻ z in Set.Ioi L, weightAll β z ∂levyMeasure α) =
      ENNReal.ofReal (massTop α β L) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    exact lintegral_weightTop ha hβ hL'
  have hM : MeckeOn (afterSet (Set.Ioi L) s) N P (intensity 2 α) :=
    meckeOn_of_satisfiesMecke hN _
  have hs := lintegral_sol_restrict_add_rpow_le heat (weightAll β) s (kprof heat s y) hA
    (measurableSet_Ioi (a:=L)) (fun _ hp he => not_lt.mpr hp.2 he) hM
    isTransitionDensity_heat (measurable_weightAll β) (isHarmonic_heat s y)
    (mass α β b L) (massTop_nonneg ha hβ hL') hC (sub_pos.mpr hr)
    (by linarith : r-1 < 1) q hq.le
  have he (m : Env (Fin 2 → ℝ)) :
      m.restrict (markSet (Set.Ioc b L)) + m.restrict (markSet (Set.Ioi L)) =
      m.restrict (markSet (Set.Ioi b)) := by
    rw [add_comm]
    exact restrict_markSet_Ioi_add hL m
  simp_rw [show 1+(r-1)=r by ring,mass_add_massTop,he,
    ← sol_indicator heat (weightAll β) s (kprof heat s y) measurableSet_Ioi,
    ← BK_indicator measurableSet_Ioc,
    tailMoment_eq (zero_lt_one.trans ha).le hβ hL' (zero_lt_one.trans hr) hr'] at hs
  exact hs.trans (h.iterate_sup hN (measurable_weight β b L) hr
    (hr'.trans ha') hB hK y hq hT)

end NonlinearEW.Ordered
