import NonlinearEW.HilbertTopProjection
import NonlinearEW.JumpMoments

/-! The heat semigroup identity needed when a terminal spatial observation
is evaluated at an earlier deterministic time. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

variable {d : ℕ} {h : Space d → ℝ} {t s C : ℝ}

theorem evolve_meas (hm : Measurable h) (t : ℝ) : Measurable (evolve h t) :=
  by
    simpa only [Function.comp_def] using (measurable_evolve hm).comp
      (show Measurable (fun x : Space d => (t,x)) by fun_prop)

theorem evolve_nn (hn : ∀ x, 0 ≤ h x) (t : ℝ) (x : Space d) : 0 ≤ evolve h t x :=
  integral_nonneg fun y => mul_nonneg (density_nn _ _ _) (hn y)

theorem ofReal_evolve (hm : Measurable h) (hn : ∀ x, 0 ≤ h x) (hC : ∀ x, ‖h x‖ ≤ C)
    (ht : 0 < t) (x : Space d) :
    ENNReal.ofReal (evolve h t x) = ∫⁻ y, heat t x y * ENNReal.ofReal (h y) := by
  have hi := (int_density ht x).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hC)
  rw [evolve, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (density_nn _ _ _) (hn _))]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (density_nn _ _ _),density,ENNReal.ofReal_toReal (heat_ne_top _ _ _)]

theorem evolve_mass (hm : Measurable h) (hi : Integrable h) (ht : 0 < t) :
    ∫ x, evolve h t x = ∫ x, h x := by
  rw [show evolve h t = (fun x => ∫ y, density t x y * h y) from rfl,
    integral_integral_swap (μ:=volume) (ν:=volume) (heat_int_pair hm hi ht)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp_rw [fun y => density_symm t y x]
  rw [integral_mul_const,integral_density ht,one_mul]

theorem evolve_add (hm : Measurable h) (hn : ∀ x, 0 ≤ h x) (hC : ∀ x, ‖h x‖ ≤ C)
    (hs : 0 < s) (ht : 0 < t) (x : Space d) :
    evolve (evolve h t) s x = evolve h (s+t) x := by
  suffices ENNReal.ofReal (evolve (evolve h t) s x) = ENNReal.ofReal (evolve h (s+t) x) by
    exact (ENNReal.ofReal_eq_ofReal_iff (evolve_nn (evolve_nn hn t) _ _) (evolve_nn hn _ _)).mp this
  rw [ofReal_evolve (evolve_meas hm _) (evolve_nn hn _) (evolve_bound hm hC ht) hs,
    ofReal_evolve hm hn hC (add_pos hs ht)]
  simp_rw [ofReal_evolve hm hn hC ht]
  have h₁ (y : Space d) :
      heat s x y * (∫⁻ z, heat t y z * ENNReal.ofReal (h z)) =
      ∫⁻ z, heat s x y * (heat t y z * ENNReal.ofReal (h z)) :=
    (lintegral_const_mul _ ((measurable_heat_right t y).mul hm.ennreal_ofReal)).symm
  simp_rw [h₁, ← mul_assoc]
  have h₂ : Measurable (fun p : Space d × Space d =>
      heat s x p.1 * heat t p.1 p.2 * ENNReal.ofReal (h p.2)) :=
    (((measurable_heat_right s x).comp measurable_fst).mul (measurable_heat.comp
      (measurable_const.prodMk measurable_id))).mul (hm.ennreal_ofReal.comp measurable_snd)
  rw [lintegral_lintegral_swap h₂.aemeasurable]
  refine lintegral_congr fun z => ?_
  have h₃ : Measurable (fun y => heat s x y * heat t y z) := by
    refine (measurable_heat_right s x).mul ?_
    simpa only [Function.comp_def] using (measurable_heat (d:=d)).comp
      (show Measurable (fun y : Space d => (t,y,z)) by fun_prop)
  rw [lintegral_mul_const _ h₃, heat_chapman_kolmogorov hs ht]

end NonlinearEW.Compensator
