import NonlinearEW.PositiveEndpoint
import NonlinearEW.OrderedApprox
import NonlinearEW.OrderedChange

/-!
# Identifying the actual flat spatial kernel at a common horizon
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]


theorem free_chi_same (n : ℕ) (τ M t T : ℝ) (u v : Row) :
    chi .free (n+1) τ M t u v = chi .free (n+1) τ M T u v := by
  apply (ENNReal.ofReal_eq_ofReal_iff (chi_nonneg ..) (chi_nonneg ..)).mp
  rw [free_chi,free_chi]
  rfl

theorem descending_inside (h : descending n t u) : withinCell n 0 t u := by
  induction n generalizing u t with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rintro (_|i) hi
    · exact h.1
    · have hh := ih h.2 i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨hh.1,hh.2.trans h.1.2⟩

theorem freeKernel_inside (τ β L : ℝ) (n : ℕ) (B : ℝ × Plane → ℝ) :
    Ordered.Inside (n+1) (Ordered.past t) (freeKernel τ β L t B n) := by
  intro p hp i hi
  have hd : descending (n+1) t (clockRow p) := by
    by_contra h
    apply hp
    rw [freeKernel,weighted,indicator_of_notMem h]
  exact (descending_inside hd i hi).2

theorem freeKernel_same (τ β L : ℝ) (n : ℕ) (ht : t ≤ T)
    (hB : ∀ q : ℝ × Plane, q.1 ∉ Set.Ioo 0 t → B q = 0) :
    freeKernel τ β L T B n = freeKernel τ β L t B n := by
  funext p
  by_cases h : descending (n+1) t (clockRow p)
  · have hd : descending (n+1) T (clockRow p) :=
      ⟨Set.Ioo_subset_Ioo_right ht h.1,h.2⟩
    rw [freeKernel,freeKernel,weighted,weighted,indicator_of_mem hd,indicator_of_mem h,
      free_chi_same n τ (β*L) T t]
  · rw [freeKernel,freeKernel,weighted,weighted]
    conv_rhs => rw [indicator_of_notMem h]
    by_cases hd : descending (n+1) T (clockRow p)
    · have ho : (p 0).1 ∉ Set.Ioo 0 t := fun hn => h ⟨hn,hd.2⟩
      rw [indicator_of_mem hd,hB _ ho,zero_mul,mul_zero]
    · rw [indicator_of_notMem hd]

/-- Factor the last heat evolution without losing the sign of the test. -/
theorem spatial_form (β b L t : ℝ) (g : ℝ × Plane → ℝ≥0∞) (h : Plane → ℝ)
    (n : ℕ) (p : Ordered.Path Plane) :
    Ordered.spatialKernel (weight β b L) 0 g (n+1) t h p =
      evolve h (t-(p 0).1) (p 0).2.1 *
      (band β b L (n+1) t p * traceRow heat g n ((p 0).1,(p 0).2.1)
        (rest (clockRow p)) (rest (placeRow p))).toReal := by
  let V := (band β b L (n+1) t p * traceRow heat g n ((p 0).1,(p 0).2.1)
        (rest (clockRow p)) (rest (placeRow p))).toReal
  have he (x : Plane) : h x * Ordered.heatKernel (weight β b L) 0 g (n+1) (t,x) p =
      NonlinearEW.density (t-(p 0).1) (p 0).2.1 x * h x * V := by
    rw [Ordered.heatKernel,heatProduct_rows,traceRow,← mul_assoc,ENNReal.toReal_mul,
      density_symm]
    change h x * (V * NonlinearEW.density (t-(p 0).1) x (p 0).2.1) = _
    ring
  rw [Ordered.spatialKernel,evolve]
  simp_rw [he]
  exact integral_mul_const V _

theorem probe_kernel (D : Flat.Probe) (τ β L : ℝ) (n : ℕ) :
    freeKernel τ β L D.t D.phi n =
      Ordered.maskedSpatialKernel (weight β 0 L) 0 Profile.flat.val
        (atomChi .free τ (β*L) D.t β) D.t D.h (n+1) := by
  funext p
  rw [Ordered.maskedSpatialKernel,spatial_form,freeKernel,weighted,band]
  by_cases h : descending (n+1) D.t (clockRow p)
  · rw [indicator_of_mem h,indicator_of_mem h,Flat.Probe.phi,
      ite_eq_left (show (p 0).1 ∈ Set.Ioo 0 D.t from h.1)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,ENNReal.toReal_zero,
      mul_zero,mul_zero]

theorem probe_kernel_same (D : Flat.Probe) (ht : D.t ≤ T) (τ β L : ℝ) (n : ℕ) :
    freeKernel τ β L T D.phi n =
      Ordered.maskedSpatialKernel (weight β 0 L) 0 Profile.flat.val
        (atomChi .free τ (β*L) D.t β) D.t D.h (n+1) :=
  (freeKernel_same _ _ _ _ ht (probe_endpoint D le_rfl).support).trans (probe_kernel D τ β L n)

theorem probe_mass (D : Flat.Probe) :
    Ordered.testMass Profile.flat.val D.t D.h = ENNReal.ofReal (probeMass D) := by
  have h := ofReal_integral_eq_lintegral_ofReal D.integrable.norm
    (ae_of_all _ fun _ => norm_nonneg _)
  simpa only [Ordered.testMass,Profile.flat,mul_one,ofReal_norm,probeMass] using h.symm

theorem probe_ends (D : Flat.Probe) : SpatialEnds Profile.flat.val D.h
    (ENNReal.ofReal D.bound * ENNReal.ofReal (probeMass D)) := by
  have hm : (∫⁻ y, ‖D.h y‖ₑ) = ENNReal.ofReal (probeMass D) := by
    simpa only [Ordered.testMass,Profile.flat,mul_one] using probe_mass D
  refine ⟨measurable_const,D.measurable,1,ENNReal.ofReal D.bound,fun _ _ => le_rfl,?_,Or.inl ?_⟩
  · exact fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (D.bounded x)
  · rw [hm,one_pow,mul_one]

end NonlinearEW.Positive
