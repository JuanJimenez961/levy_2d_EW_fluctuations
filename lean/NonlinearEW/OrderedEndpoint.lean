import NonlinearEW.OrderedWindow

/-!
# Bounded spatial factors, one integrable

Either end of the heat product may supply the integrable factor.
The resulting estimates depend only on the two suprema and this
one integral.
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
open NonlinearEW.Positive (Region U pointConstant bridgeConstant spatialConstant
  pointCorrection bridgeCorrection)
variable {ρ : ℝ}

structure Endpoint (m : Profile) (φ : (Fin 2 → ℝ) → ℝ) (A B : ℝ≥0∞) : Prop where
  spatial : SpatialEnds m.val φ B
  bound : ∀ t, 0 < t → testMass m.val t φ ≤ A
  first : A ≠ ∞
  second : B ≠ ∞

variable {A H : ℝ≥0∞} {m : Profile} {f : (Fin 2 → ℝ) → ℝ}

attribute [local irreducible] heat

lemma initial_mass (hf : Measurable f) (hc : 0 ≤ c) (hb : ∀ x, f x ≤ c)
    (ht : 0 < t) :
    (∫⁻ x, (Profile.fromInitial f hf hc hb).val (t,x)) ≤ ∫⁻ y, ‖f y‖ₑ := by
  have hst : Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (t,z.1,z.2)) := by fun_prop
  have hheat : Measurable (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => heat t z.1 z.2) :=
    (measurable_heat (d:=2)).comp hst
  have hm : Measurable (uncurry fun x y => ENNReal.ofReal (f y) * heat t x y) :=
    (hf.ennreal_ofReal.comp measurable_snd).mul hheat
  calc
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f y) * heat t x y := by
      refine lintegral_congr fun x => ?_
      simp only [Profile.fromInitial,initialProfile,ite_eq_right ht.ne',kprof,sub_zero]
      rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (measurable_heat_right _ _)]
      rfl
    _ ≤ _ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine lintegral_mono fun y => ?_
      have hs (x : Fin 2 → ℝ) : heat t x y = heat t y x := by
        simp only [heat_eq]
        simp_rw [fun i => sub_sq_comm (x i) (y i)]
      simp_rw [hs]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heat_lintegral_eq_one ht,
        mul_one,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)

namespace Endpoint

lemma finite (h : Endpoint m φ A B) (ht : 0 < t) : testMass m.val t φ ≠ ∞ :=
  ne_top_of_le_ne_top h.first (h.bound t ht)

theorem of_test (m : Profile) (hφ : Measurable φ) (hi : Integrable φ)
    (hh : ∀ x, ‖φ x‖ₑ ≤ H) (hf : H ≠ ∞) :
    Endpoint m φ ((∫⁻ x, ‖φ x‖ₑ) * ENNReal.ofReal m.size)
      (H * (∫⁻ x, ‖φ x‖ₑ) * (ENNReal.ofReal m.size)^2) := by
  have he : (∫⁻ x, ‖φ x‖ₑ) ≠ ∞ := hi.hasFiniteIntegral.ne
  refine ⟨SpatialEnds.of_test m.heatFlow.measurable hφ (fun q hq => m.bound q hq.le) hh,
    ?_,ENNReal.mul_ne_top he ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf he) (by finiteness)⟩
  intro t ht
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => mul_le_mul' le_rfl (m.bound (t,x) ht.le)

theorem of_profile (hφ : Measurable φ) (hh : ∀ x, ‖φ x‖ₑ ≤ H) (hf : H ≠ ∞)
    (hm : ∀ t, 0 < t → (∫⁻ y, m.val (t,y)) ≤ A) (ha : A ≠ ∞) :
    Endpoint m φ (H * A) (H^2 * (ENNReal.ofReal m.size*A)) := by
  refine ⟨SpatialEnds.of_initial m.heatFlow.measurable hφ (fun q hq => m.bound q hq.le) hh hm,
    ?_,ENNReal.mul_ne_top hf ha,
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hf) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)⟩
  intro t ht
  refine le_trans ?_ (mul_le_mul' le_rfl (hm t ht))
  rw [← lintegral_const_mul' _ _ hf]
  exact lintegral_mono fun x => mul_le_mul' (hh x) le_rfl

theorem of_initial (hf : Measurable f) (hc : 0 ≤ c) (hb : ∀ x, f x ≤ c)
    (hi : Integrable f) (hφ : Measurable φ) (hh : ∀ x, ‖φ x‖ₑ ≤ H) (hH : H ≠ ∞) :
    Endpoint (Profile.fromInitial f hf hc hb) φ (H * ∫⁻ y, ‖f y‖ₑ)
      (H^2 * (ENNReal.ofReal c * (∫⁻ y, ‖f y‖ₑ))) :=
  of_profile hφ hh hH (fun _ ht => initial_mass hf hc hb ht) hi.hasFiniteIntegral.ne

theorem integrable (h : Endpoint m φ A B) (ht : 0 < t) :
    Integrable (fun x => φ x * m.real (t,x)) := by
  have hm : Measurable (fun x => φ x * m.real (t,x)) :=
    h.spatial.test.mul (m.real_meas.comp (measurable_const.prodMk measurable_id))
  refine ⟨hm.aestronglyMeasurable,lt_of_le_of_lt ?_ (h.finite ht).lt_top⟩
  refine lintegral_mono fun x => ?_
  rw [eNorm_mul,Profile.real,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (m.finite (t,x) ht.le)]

theorem full_integrable (h : Endpoint m φ A B) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (ht : 0 < t) :
    ∀ᵐ ω ∂P, Integrable fun x => φ x * m.full N α β (t,x) ω := by
  have hm : Measurable (uncurry fun x => m.full N α β (t,x)) := full_slice m.heatFlow.measurable
  exact (tested_product_integrable hm h.spatial.test (h.finite ht)
    ENNReal.one_ne_top (fun x => by
      rw [mul_one,m.full_enorm (q:=(t,x)) hN ha ha' hβ ht.le])).prod_left_ae

end Endpoint
end NonlinearEW.Ordered
