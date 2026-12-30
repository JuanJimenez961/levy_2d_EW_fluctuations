import NonlinearEW.OrderedFiber

/-!
# The stochastic lower bound for an arbitrary restarted product

The isometry isolates one term of the full admissible approximation.
The admissibility probability and Gaussian spatial comparison on each
fiber bound that term below by the squared norm of the witness, times
the product probability of passing the auxiliary mark tests.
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
open NonlinearEW.Positive (zipRow row_prod row_prod_swap raw_row chi)
variable {ξ : ℝ}

theorem Witness.lintegral (h : Witness α β L b t s x k F) (ht : 0 ≤ t)
    (hg : Measurable (flatKernel α β L t x k)) :
    (∫⁻ p, ENNReal.ofReal (passRate (2-α) b ^ (k+1)) * ENNReal.ofReal (F p) ^ 2
        ∂simplex (intensity 2 α) k t) ≤
      ∫⁻ p, ENNReal.ofReal (F p) * ENNReal.ofReal (flatKernel α β L t x k p)
        ∂simplex (intensity 2 α) k t := by
  have hm := h.sq.meas
  rw [by_locations α (by fun_prop) (fun p hn => h.ordered p fun hz => hn (by simp [hz])),
    by_locations α (by fun_prop) (fun p hn => h.ordered p fun hz => hn (by simp [hz]))]
  exact lintegral_mono fun u => lintegral_mono (h.location ht u)

theorem Witness.deterministic (h : Witness α β L b t s x k F) (ht : 0 ≤ t)
    (hg : Square (simplex (intensity 2 α) k t) (flatKernel α β L t x k)) :
    passRate (2-α) b ^ (k+1) * (∫ p, F p ^ 2 ∂simplex (intensity 2 α) k t) ≤
      ∫ p, F p * flatKernel α β L t x k p ∂simplex (intensity 2 α) k t := by
  have hr (p : Path Plane) : 0 ≤ F p * flatKernel α β L t x k p :=
    mul_nonneg (h.nonneg p) (flatKernel_nonneg ..)
  have hi := (memLp_two_iff_integrable_sq h.sq.meas.aestronglyMeasurable).mp h.sq.lp
  have hj : Integrable (fun p => F p * flatKernel α β L t x k p)
      (simplex (intensity 2 α) k t) := h.sq.lp.integrable_mul hg.lp
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hr)).mp ?_
  rw [ENNReal.ofReal_mul (pow_nonneg (passRate_pos _ _).le _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hr),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_pow (h.nonneg _),ENNReal.ofReal_mul (h.nonneg _)]
  exact h.lintegral ht hg.meas

theorem Witness.pairing (h : Witness α β L b t s x k F) (ht : 0 ≤ t)
    (hY : SecondSeries (intensity 2 α) t (flatKernel α β L t x))
    (hN : SatisfiesMecke N P (intensity 2 α)) :
    passRate (2-α) b ^ (k+1) * (∫ ω, h.sq.variableL2 hN ω ^ 2 ∂P) ≤
      ∫ ω, h.sq.variableL2 hN ω * hY.value hN ω ∂P := by
  rw [h.sq.variance,hY.pairing]
  exact h.deterministic ht (hY.square _)

end NonlinearEW.Ordered
