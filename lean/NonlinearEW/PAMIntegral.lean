import NonlinearEW.PAMIntegrand

/-!
# The untruncated predictable mild equation in both libraries

There is no upper cutoff in this equation. The integral is the unique
extension by simple predictable approximation as well as the raw-cutoff
limit. Each conclusion is at a fixed deterministic endpoint.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete] {α : ℝ}
  {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity d α))
  (ha : 1 < α) (hb : α < 2)
  {β : ℝ}

omit [IsSFiniteKernel N] [P.IsComplete] in
include hN ha in
theorem heat_identity (hβ : 0 ≤ β) (q : SpaceTime d) :
    ∀ᵐ ω ∂P, ∀ z, ‖integrand α β N q (coordinates d z,ω)‖ₑ ^ α =
      (region q).indicator
        (fun v => (ENNReal.ofReal β)^α * linkValue α β N q v ω ^ α) z := by
  filter_upwards [ae_predictableSolution_eq_uStar (β:=β) hN] with ω hw
  intro z
  change ‖(if z.1 ∈ Ioo 0 q.1 then β*(heat (q.1-z.1) q.2 z.2).toReal else 0) *
    predictableSolution α β N (z.1.toNNReal,ω) z.2‖ₑ ^ α = _
  have ha0 := zero_lt_one.trans ha
  by_cases hz : z.1 ∈ Ioo 0 q.1
  · rw [indicator_of_mem (show z ∈ region q from ⟨hz,mem_univ _⟩),ite_eq_left hz,hw,
      Real.coe_toNNReal _ hz.1.le,Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hβ ENNReal.toReal_nonneg) (uStar_nonneg _ _ _ _)),
      mul_assoc, ENNReal.ofReal_mul hβ,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (heat_ne_top _ _ _),ENNReal.mul_rpow_of_nonneg _ _ ha0.le]
    rfl
  · rw [ite_eq_right hz,zero_mul,eNorm_zero,ENNReal.zero_rpow_of_pos ha0,
      indicator_of_notMem (show z ∉ region q from fun h => hz h.1)]

omit [P.IsComplete] in
include hN ha hb in
theorem heat_energy (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (q : SpaceTime d) :
    ∀ᵐ ω ∂P, energy α (integrand α β N q) ω ≠ ∞ := by
  filter_upwards [heat_identity hN ha hβ q,link_alpha hN ha hb hd hβ q] with ω he hi
  have hc := ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans ha).le
    (show ENNReal.ofReal β ≠ ∞ from ENNReal.ofReal_ne_top)
  rw [energy,← (preserving d).lintegral_comp_emb (coordinates d).measurableEmbedding]
  simp_rw [he]
  have hs : region q ⊆ times d := fun _ hz => ⟨hz.1.1,mem_univ _⟩
  have hm : MeasurableSet (region q) := measurableSet_Ioo.prod MeasurableSet.univ
  rw [lintegral_indicator hm,Measure.restrict_restrict hm,inter_eq_left.mpr hs,
    lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_ne_top hc hi

theorem mild_integral (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β)
    (t : ℝ≥0) (x : Fin d → ℝ) :
    (basis hN ha hb).IsIntegral (integrand α β N (t,x))
      (fun ω => predictableSolution α β N (t,ω) x - 1) := by
  let q : SpaceTime d := (t,x)
  obtain ⟨⟨J,hJ,_⟩,hw⟩ := exists_unique_poisson_mild_integral hN ha hb hd hβ t x
  refine raw_isIntegral hN ha hb (integrand_pred hN ha hb β q) (heat_energy hN ha hb hd hβ q)
    (fun n => ?_) tendsto_invLevel ?_
  · exact finite_of_agrees hN ha hb (mild_agrees hN hβ (invLevel_pos _) q)
      (lintegral_Gmild_ne_top hN ha hb hd hβ (invLevel_pos n) q)
  · refine (hJ.comp inv_right).congr (fun n => ?_) ?_
    · filter_upwards [ae_predictableCutoffConvolution_eq (β:=β) hN,
        mild_agrees hN hβ (invLevel_pos n) q] with ω he hh
      exact (he (invLevel n) q).trans
        (centered_eq hN ha hb (supported_mild _ _ _ _) hh).symm
    · filter_upwards [hw J hJ] with ω he
      rw [he]
      ring

theorem mild_daniell (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β)
    (t : ℝ≥0) (x : Fin d → ℝ) :
    (basis hN ha hb).DaniellIntegrable (integrand α β N (t,x)) ∧
    (basis hN ha hb).Extension (integrand α β N (t,x))
      (fun ω => predictableSolution α β N (t,ω) x - 1) := by
  have hp := integrand_pred hN ha hb β (t,x)
  exact ⟨(daniell_stable hN ha hb hp).mpr (heat_energy hN ha hb hd hβ _),
    (Noise.extension_iff_integral hp).mpr (mild_integral hN ha hb hd hβ t x)⟩

end NonlinearEW.Transport
