import NonlinearEW.Kernels

/-! Heat averages for bounded signed profiles. No restriction on the dimension. -/
open MeasureTheory ProbabilityTheory StablePAM Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW
abbrev Space (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def density (t : ℝ) (x y : Space d) : ℝ := (heat t x y).toReal

theorem density_nn (t : ℝ) (x y : Space d) : 0 ≤ density t x y :=
  ENNReal.toReal_nonneg

theorem density_symm (t : ℝ) (x y : Space d) : density t x y = density t y x := by
  simp only [density, heat_eq]
  simp_rw [fun i => sub_sq_comm (x i) (y i)]

theorem measurable_density :
    Measurable (fun q : ℝ × Space d × Space d => density q.1 q.2.1 q.2.2) :=
  measurable_heat.ennreal_toReal

theorem measurable_heat_right (t : ℝ) (x : Space d) : Measurable (heat t x) :=
  by
    have H : Measurable (fun y : Space d => (t,x,y)) := by fun_prop
    simpa only [Function.comp_def] using (measurable_heat (d := d)).comp H

theorem int_density {t : ℝ} (ht : 0 < t) (x : Space d) : Integrable (density t x) :=
  integrable_toReal_of_lintegral_ne_top (measurable_heat_right t x).aemeasurable
    (by rw [heat_lintegral_eq_one ht]; exact ENNReal.one_ne_top)

theorem integral_density {t : ℝ} (ht : 0 < t) (x : Space d) :
    (∫ y, density t x y) = 1 := by
  unfold density
  rw [integral_toReal (measurable_heat_right t x).aemeasurable
    (ae_of_all _ (fun y => by rw [heat_eq]; exact ENNReal.ofReal_lt_top)),
    heat_lintegral_eq_one ht, ENNReal.toReal_one]

def evolve (φ : Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  ∫ y, density t x y * φ y

theorem measurable_evolve {φ : Space d → ℝ} (hm : Measurable φ) :
    Measurable (fun q : SpaceTime d => evolve φ q.1 q.2) := by
  have h : Measurable (fun p : SpaceTime d × Space d => density p.1.1 p.1.2 p.2 * φ p.2) :=
    (measurable_density.comp
      (show Measurable (fun p : SpaceTime d × Space d => (p.1.1,p.1.2,p.2)) by fun_prop)).mul
        (hm.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem evolve_bound {φ : Space d → ℝ} {C : ℝ} (hm : Measurable φ)
    (hC : ∀ x, ‖φ x‖ ≤ C) {t : ℝ} (ht : 0 < t) (x : Space d) :
    ‖evolve φ t x‖ ≤ C := by
  have hi := (int_density ht x).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hC)
  calc
    _ ≤ ∫ y, ‖density t x y * φ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, density t x y * C := by
      apply integral_mono hi.norm ((int_density ht x).mul_const _)
      intro y
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (density_nn t x y)]
      exact mul_le_mul_of_nonneg_left (hC y) (density_nn t x y)
    _ = C := by rw [integral_mul_const, integral_density ht, one_mul]

theorem heat_int_pair {h : Space d → ℝ} (hm : Measurable h) (hi : Integrable h)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun q : Space d × Space d => density t q.1 q.2 * h q.2) := by
  have hm' : Measurable (fun q : Space d × Space d => density t q.1 q.2 * h q.2) :=
    (measurable_density.comp
      (show Measurable (fun q : Space d × Space d => (t,q.1,q.2)) by fun_prop)).mul
      (hm.comp measurable_snd)
  have he (y : Space d) : (∫ x, ‖density t x y * h y‖) = ‖h y‖ := by
    simp_rw [fun x => density_symm t x y, norm_mul,
      fun x => Real.norm_of_nonneg (density_nn t y x)]
    rw [integral_mul_const, integral_density ht, one_mul]
  change Integrable _ ((volume : Measure (Space d)).prod volume)
  rw [integrable_prod_iff' hm'.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ (fun y => ?_)
    simp_rw [fun x => density_symm t x y]
    exact (int_density ht y).mul_const _
  · simp_rw [he]
    exact hi.norm

theorem evolve_contraction {h : Space d → ℝ} (hm : Measurable h) (hi : Integrable h)
    {t : ℝ} (ht : 0 < t) :
    Integrable (evolve h t) ∧ (∫ x, ‖evolve h t x‖) ≤ ∫ x, ‖h x‖ := by
  have hpair := heat_int_pair hm hi ht
  change Integrable _ ((volume : Measure (Space d)).prod volume) at hpair
  refine ⟨hpair.integral_prod_left, ?_⟩
  calc
    _ ≤ ∫ x, ∫ y, ‖density t x y * h y‖ :=
      integral_mono hpair.integral_prod_left.norm hpair.integral_norm_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ y, ∫ x, ‖density t x y * h y‖ := integral_integral_swap hpair.norm
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun y => ?_)
      simp_rw [fun x => density_symm t x y, norm_mul,
        fun x => Real.norm_of_nonneg (density_nn t y x)]
      rw [integral_mul_const, integral_density ht, one_mul]

end NonlinearEW
