import NonlinearEW.OrderedCross

/-!
# Mean square comparison with the true block product

The right-hand side involves the deterministic subcritical series and
two products of the actual block variances. All terms are on the same
Poisson space.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (Plane Setup Control Slab area strictMass totalMass fixedUpper fromLog)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat blockTerm Arrangement.layer Arrangement.patch
variable {α β κ τ M L a t b K d : ℝ}
  {n k l i j m J : ℕ} {x : Plane} {s r : ℝ} {F : Path Plane → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
  (h : Arrangement α β κ t M K b) (hN : SatisfiesMecke N P (intensity 2 α))
open NonlinearEW.Positive (Region U pointCorrection)
open NonlinearEW.White (Profile)
variable {G ρ T : ℝ}

omit [IsProbabilityMeasure P] in
lemma sub_square {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    v P (fun ω => Y ω - X ω) = v P Y + v P X - 2*(∫ ω, X ω * Y ω ∂P) := by
  have hi := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  have hj := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  have hk : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
  unfold v
  simp_rw [show ∀ x y : ℝ, (y-x)^2 = y^2 + x^2 - 2*(x*y) from fun x y => by ring]
  rw [integral_sub (hj.fun_add hi) (hk.const_mul _),integral_add hj hi,integral_const_mul]

def secondError (κ M τ T G ρ : ℝ) :=
  U (κ/(4*Real.pi)) + pointCorrection G ρ T M * κ * τ

theorem Arrangement.point_product
    (hd : AdmissibleData α β (globalCap β M t) t T κ G)
    (hr : Region κ (t*M) (2-α) T G ρ) (x : Plane) (m J : ℕ) :
    v P (fun ω => hd.point hN Profile.flat x ω - productOf (h.rowSum hN x m) J ω) ≤
      secondError κ (t*M) (2-α) T G ρ +
        vProduct P (h.rowSum hN x m) 1 J -
        2 * (passRate (2-α) b * vProduct P (h.rowSum hN x m) (passRate (2-α) b ^ m) J) := by
  have he : Region κ (β * globalCap β M t) (2-α) T G ρ := by
    rw [globalCap_scale h.beta]
    exact hr
  have h₂ := hd.point_fixed he hN x
  rw [globalCap_scale h.beta] at h₂
  have hp := h.product_square hN x m J
  have hy := hd.pointSeries Profile.flat x
  have hl : MemLp (hd.point hN Profile.flat x) 2 P := hy.value_memLp hN
  rw [sub_square hp.1 hl,hp.2]
  exact sub_le_sub (add_le_add h₂ le_rfl) (mul_le_mul_of_nonneg_left
    (h.cross hN (x:=x) hy m J) (by norm_num))

end NonlinearEW.Ordered
