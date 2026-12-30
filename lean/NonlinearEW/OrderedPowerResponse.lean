import NonlinearEW.OrderedPowerTest

/-!
# Fractional-power response at a deterministic row of jumps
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
attribute [local irreducible] response D profileVersion

omit [IsProbabilityMeasure P] in
lemma mixed_sum {ι : Type*} (S : Finset ι) {F : Ω → ℝ≥0∞} {G : ι → Ω → ℝ≥0∞}
    {Y : ι → ℝ≥0∞} {A : ℝ≥0∞} (hf : Measurable F) (hg : ∀ i ∈ S, Measurable (G i))
    (h : ∀ i ∈ S, (∫⁻ ω, F ω * G i ω ^ r ∂P) ≤ A * Y i ^ r) (hr : 0 ≤ r)
    (u : ℝ≥0∞) (n : ℕ) :
    (∫⁻ ω, F ω * (2^n * ∑ i ∈ S, (G i ω / u) ^ r) ∂P) ≤
      2^n * (A * ∑ i ∈ S, (Y i / u) ^ r) := by
  simp_rw [mul_left_comm _ ((2:ℝ≥0∞)^n),mul_sum]
  rw [lintegral_finsetSum (f:=fun i ω => 2^n * (F ω * (G i ω / u) ^ r)) S (fun i hi => measurable_const.mul
    (hf.mul (((hg i hi).div_const u).pow_const r)))]
  refine sum_le_sum fun i hi => ?_
  rw [lintegral_const_mul (f:=fun ω => F ω * (G i ω / u) ^ r) _ (hf.mul (((hg i hi).div_const u).pow_const r))]
  refine mul_le_mul' le_rfl ?_
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hr,div_eq_mul_inv,← mul_assoc]
  rw [lintegral_mul_const (f:=fun ω => F ω * G i ω ^ r) _ (hf.mul ((hg i hi).pow_const r))]
  exact mul_le_mul' (h i hi) le_rfl

theorem BridgeBound.power_response (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hd : HeatData α w s (kprof heat s y) c)
    (hr : 1 < r) (hr' : r ≤ 2) (hb : 1 ≤ B) (hR : 0 ≤ R)
    (hq : s < q.1) (hT : q.1-s ≤ T) (hu : u ≠ 0) (hu' : u ≠ ∞)
    (n : ℕ) (p : Path (Fin 2 → ℝ)) :
    ‖response N P α w s (kprof heat s y) c
      (powerTest u r R (profileVersion α w s (kprof heat s y) c q)) n q p‖ₑ ≤
      2^n * ((B ^ (n+1) * heatProduct w s (kprof heat s y) n q p) *
        ∑ J ∈ (range n).powerset, (heatProduct w s (kprof heat s y) J.card q
          (subrow n p (bits J)) / u) ^ (r-1)) := by
  by_cases hp : between s n q.1 p
  · rw [response_on q hp]
    let F := fun J ω => coefficient heat w s (kprof heat s y) c (N ω) n q p J
    have hm (J) : Measurable (F J) := coefficient_meas hd.meas hd.harmonic.measurable q J
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans (lintegral_mono_ae ?_)
      (mixed_sum (range n).powerset (F:=F (range n)) (G:=F)
        (Y:=fun J => heatProduct w s (kprof heat s y) J.card q (subrow n p (bits J)))
        (hm _) (fun J _ => hm J) (fun _ hj => h.mixed hN hd.meas hr hb y hq hT hp
          (mem_powerset.mp hj)) (sub_nonneg.mpr hr.le) u n))
    filter_upwards [D_profile hN hd.meas hd.harmonic hd.nonneg hd.mass
      hd.weight_finite hd.finite q hq.le hp] with ω hω
    have he := D_powerTest hω hu hu' hr hr' hR
    rw [card_range] at he
    rw [eNorm_mul,hω _ (Finset.Subset.refl _),Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le he
  · rw [response_off q hp,eNorm_zero]
    exact zero_le

end NonlinearEW.Ordered
