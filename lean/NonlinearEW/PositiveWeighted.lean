import NonlinearEW.PositiveSignedInput

/-!
# Uniform bounds for arbitrary finite linear combinations

All estimates can use the sum of absolute coefficients. This one
bound allows both the number of observations and their coefficients
to vary.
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
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}


variable {R : ℝ} {c : ι → ℝ}

theorem coefficients_nn (hc : ∑ i, |c i| ≤ R) : 0 ≤ R :=
  (sum_nonneg fun _ _ => abs_nonneg _).trans hc

theorem combined_const_le (hc : ∑ i, |c i| ≤ R) (h : 0 ≤ H) :
    combinedBound (fun _ => H) c ≤ R*H := by
  rw [combinedBound,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc h

theorem Endpoint.relax (e : Endpoint T B H V) {H' V' : ℝ}
    (h : H ≤ H') (v : V ≤ V') : Endpoint T B H' V' :=
  ⟨e.meas,e.support,fun q => (e.size q).trans h,e.int,fun s => (e.mass s).trans v⟩

theorem uniform_endpoint (a : ι → Datum T H V) (hc : ∑ i, |c i| ≤ R)
    (hH : 0 ≤ H) (hV : 0 ≤ V) :
    Endpoint T (assembly (fun i => (a i).factor) c) (R*H^2) (R*(H*V)) :=
  (Endpoint.combine (fun i => (a i).endpoint) c).relax (combined_const_le hc (sq_nonneg _))
    (combined_const_le hc (mul_nonneg hH hV))

theorem uniform_scaled (a : ι → Datum T H V) (hc : ∑ i, |c i| ≤ R)
    (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hN : SatisfiesMecke N P (intensity 2 α)) (r : Ready x α β κ L T G ρ K c₀) :
    scaled hN r.setup (uniform_endpoint a hc hH hV).control r.tuned.region =ᵐ[P]
      fun ω => ∑ i, c i * scaled hN r.setup (a i).endpoint.control r.tuned.region ω := by
  have he := scaled_assembly hN r.setup r.tuned.region (fun i => (a i).endpoint) c
  exact he

omit [IsProbabilityMeasure P] in
theorem sum_v {X : ι → Ω → ℝ} (hx : ∀ i, MemLp (X i) 2 P)
    (hc : ∑ i, |c i| ≤ R) (hA : 0 ≤ A) (hv : ∀ i, Normal.v P (X i) ≤ A) :
    Normal.v P (fun ω => ∑ i, c i * X i ω) ≤ R^2 * A := by
  have hl : MemLp (fun ω => ∑ i, c i * X i ω) 2 P :=
    memLp_finsetSum _ fun i _ => (hx i).const_mul _
  have hi (i : ι) := (hx i).integrable_sq.const_mul |c i|
  have hu := (integrable_finsetSum univ fun i _ => hi i).const_mul (∑ i, |c i|)
  refine (integral_mono hl.integrable_sq hu ?_).trans ?_
  · intro ω
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => abs_nonneg (c i)) (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
    intro i _
    rw [mul_pow,← mul_assoc,← sq,sq_abs]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  have hn : 0 ≤ ∑ i, |c i| := sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∑ i, ∫ ω, |c i| * (X i ω)^2 ∂P ≤ (∑ i, |c i|) * A := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs hn).trans ?_
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hc 2) hA

omit [IsProbabilityMeasure P] in
theorem v_split {X Y Z : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hz : MemLp Z 2 P) :
    Normal.v P (fun ω => X ω - Z ω) ≤
      2*(Normal.v P (fun ω => Y ω - X ω) + Normal.v P (fun ω => Y ω - Z ω)) := by
  have h₁ := (hy.sub hx).integrable_sq
  have h₂ := (hy.sub hz).integrable_sq
  refine (integral_mono (hx.sub hz).integrable_sq ((h₁.add h₂).const_mul 2) ?_).trans_eq ?_
  · intro ω
    simp only [Pi.sub_apply,Pi.add_apply]
    nlinarith [sq_nonneg (2*Y ω-X ω-Z ω)]
  rw [integral_const_mul]
  exact congrArg (2 * ·) (integral_add h₁ h₂)

end NonlinearEW.Positive
