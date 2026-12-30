import NonlinearEW.StrongSpaceMask
import NonlinearEW.OrderedPropPower
import NonlinearEW.Flat

/-!
# An exact heat-energy bound for signed projections of the point approximation
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β b L κ G ρ t T M r e : ℝ}

open NonlinearEW.Positive NonlinearEW.Ordered NonlinearEW.White
attribute [local irreducible] StablePAM.heat masked maskedSpatial evolve

def sieve (α β L t : ℝ) := atomChi (X:=Plane) .point (2-α) (β*L) t β

lemma sieve_mask (α β L t : ℝ) : Mask (sieve α β L t) := atomChi_mask ..

def process (N : Kernel Ω (Atom Plane)) (α β b L t : ℝ) (ω : Ω) (x : Plane) :=
  masked α (weight β b L) 0 Profile.flat.val (sieve α β L t) (t,x) (N ω)

omit [IsSFiniteKernel N] in
lemma process_meas (α β b L t : ℝ) :
    Measurable (uncurry (process N α β b L t)) :=
  (measurable_masked (measurable_weight β b L) Profile.flat.heatFlow.measurable 0 α
    (sieve_mask α β L t)).comp
      ((measurable_const.prodMk measurable_snd).prodMk (N.measurable.comp measurable_fst))

def budget (G ρ : ℝ) := (4 * Real.pi) * (2 * baseConstant G ρ)

lemma budget_pos (G ρ : ℝ) : 0 < budget G ρ := by
  have := baseConstant_pos G ρ
  unfold budget
  positivity

variable (D : Flat.Probe)

def tested (α β b L : ℝ) := maskedSpatialKernel (weight β b L) 0 Profile.flat.val
  (sieve α β L D.t) D.t D.h

def probeMass := ∫⁻ q, ‖D.phi q‖ₑ ^ 2

lemma probeMass_finite : probeMass D ≠ ∞ := by
  have hi : Integrable (fun q => D.phi q ^ 2) := D.kernel ▸ D.data.o.asTest.sq
  unfold probeMass
  simp only [← eNorm_pow]
  exact hi.hasFiniteIntegral.ne

lemma probeMass_response : probeMass D = ∫⁻ s in Ioo 0 D.t, response D.h D.t s := by
  have hm : Measurable D.phi := D.kernel ▸ D.data.o.asTest.meas
  rw [probeMass,Measure.volume_eq_prod,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable,
    ←lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo 0 D.t
  · simp [Flat.Probe.phi,hs,response]
  · simp [Flat.Probe.phi,hs]

lemma tested_energy (H : ExpData α β L D.t T κ G ρ e) (hb : 0 ≤ b) :
    (∑' n, ∫⁻ p, ‖tested D α β b L (n+1) p‖ₑ ^ 2
        ∂simplex (intensity 2 α) (n+1) D.t) ≤
      probeMass D * ENNReal.ofReal (budget G ρ * (κ * (2-α))) := by
  have hw := weighted_series H.upper H.lambda.le H.size H.horizon
    (H.pos.le.trans H.horizon) H.inside H.denominator (response_meas D.measurable D.t)
  rw [probeMass_response]
  refine le_trans (le_trans (tsum_le_tsum ?_) hw)
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
  · intro n
    exact weighted_mask (zero_lt_one.trans H.alpha).le H.upper H.coupling hb H.scale L n
      (shaped_meas D.measurable D.t n) (shaped_bound β b L D.t D.h n)
      (fun _ => shaped_square D.measurable)
  · have ht := sub_pos.mpr H.upper
    exact (mul_le_mul_of_nonneg_left H.region.enlargedC_linear
      (by positivity : 0 ≤ 4*Real.pi*(2-α))).trans_eq (by unfold budget; ring)

lemma tested_series (H : ExpData α β L D.t T κ G ρ e) (hb : 0 ≤ b) :
    SecondSeries (intensity 2 α) D.t (tested D α β b L) :=
  ⟨measurable_maskedSpatialKernel (measurable_weight _ _ _) Profile.flat.heatFlow.measurable 0
    (sieve_mask ..) _ D.measurable,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (probeMass_finite D) ENNReal.ofReal_ne_top)
      (tested_energy D H hb)⟩



lemma tested_zero (α β b L : ℝ) : tested D α β b L 0 0 = ∫ x, D.h x := by
  simp [tested,maskedSpatialKernel,sieve,atomChi_zero,spatialKernel,heatKernel,heatProduct,Profile.flat]

lemma tested_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L D.t T κ G ρ e) (hb : 0 < b) (hL : b ≤ L) :
    (tested_series D H hb.le).value hN =ᵐ[P]
      fun ω => ∫ x, D.h x * process N α β b L D.t ω x := by
  have hh := band_heatData Profile.flat.heatFlow Profile.flat.finite H.alpha H.coupling.le hb hL
  have hm : testMass Profile.flat.val D.t D.h ≠ ∞ := by
    simpa [testMass,Profile.flat] using D.integrable.hasFiniteIntegral.ne
  have hf := hh.maskedSpatial_fubini hN (sieve_mask α β L D.t) D.ht.le D.measurable hm
  unfold maskedSpatial at hf
  exact ((tested_series D H hb.le).value_ae hN
    (hh.spatial_first (sieve_mask ..) D.ht.le D.measurable hm)).trans
      hf

theorem tested_square (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L D.t T κ G ρ e) (hb : 0 < b) (hL : b ≤ L) :
    (∫⁻ ω, ‖(∫ x, D.h x * process N α β b L D.t ω x) - (∫ x, D.h x)‖ₑ ^ 2 ∂P) ≤
      probeMass D * ENNReal.ofReal (budget G ρ * (κ * (2-α))) := by
  refine le_trans ?_ (tested_energy D H hb.le)
  have he := (tested_series D H hb.le).variance_enorm hN
  rw [tested_zero] at he
  exact le_of_eq ((lintegral_congr_ae ((tested_ae D hN H hb hL).symm.mono
    fun _ h => congrArg (fun x : ℝ => ‖x - (∫ x, D.h x)‖ₑ ^ 2) h)).trans he)


end NonlinearEW.StrongSpace
