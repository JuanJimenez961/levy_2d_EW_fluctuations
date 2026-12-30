import NonlinearEW.OrderedGeometric

/-!
# Deterministic limits along a near-critical sequence

The coupling parameter is allowed to vary with the stability index.
The block width, polynomial order, normalized cap and margin are
held fixed for this first limit.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (A C U radius critical subcritical strictMass totalMass zParam
  fromLog fixedUpper Region minimumCap)
open Real
variable {z g G ρ τ t b K M : ℝ} {m n i j J : ℕ}
  {α β κ : ℕ → ℝ}

structure Approach (α β κ : ℕ → ℝ) (g : ℝ) : Prop where
  lower : ∀ n, 0 < α n
  upper : ∀ n, α n < 2
  beta : ∀ n, 0 < β n
  strength : ∀ n, 0 < κ n
  coupling : ∀ n, α n * β n ^ α n = κ n * (2-α n)^2
  index : Tendsto α atTop (𝓝 2)
  parameter : Tendsto κ atTop (𝓝 g)

structure Design (t M K b : ℝ) : Prop where
  horizon : 0 < t
  cap : 1 ≤ M
  width : 0 < K
  margin : 0 < b

lemma Design.cap_pos (D : Design t M K b) : 0 < M := zero_lt_one.trans_le D.cap

def duration (α : ℕ → ℝ) (n : ℕ) := 2-α n

def localMass (α κ t M K b : ℝ) (m j : ℕ) :=
  totalMass m (localLambda α κ (scaleAt t K j)) M (2-α) b

def limitMass (g K b : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, (4*π) * (Positive.d (i+1) * (g/(4*π)) ^ (i+1) *
    exp (-(2*b)) ^ (i+1)) * (decayOrder K i)⁻¹

lemma limitMass_eq (g K b : ℝ) (m : ℕ) :
    K/(4*π) * limitMass g K b m = captured g K b m := by
  rw [limitMass,captured,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [logCoefficient,decayOrder,mul_inv]
  have hp : (4:ℝ)*π ≠ 0 := by positivity
  rw [div_eq_mul_inv,mul_assoc K,mul_assoc (4*π),← mul_assoc (4*π)⁻¹,
    inv_mul_cancel₀ hp,one_mul]
  ring

namespace Approach
variable (h : Approach α β κ g) (D : Design t M K b)

include h

lemma tau_pos (n : ℕ) : 0 < duration α n := sub_pos.mpr (h.upper n)

lemma tau_zero : Tendsto (duration α) atTop (𝓝 0) := by
  unfold duration
  simpa only [sub_self] using h.index.const_sub 2

lemma tau_right : Tendsto (duration α) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.tau_zero,Eventually.of_forall h.tau_pos⟩

include D in
lemma arranged :
    ∀ᶠ n in atTop, Arrangement (α n) (β n) (κ n) t M K b := by
  filter_upwards [h.tau_zero.eventually (slack_eventually D.margin t K)] with n hs
  exact ⟨h.lower n,h.upper n,h.beta n,h.strength n,h.coupling n,D.horizon,D.cap,D.width.le,
    D.margin.le,hs⟩

lemma slope (ht : 0 < t) (hM : 0 < M) :
    Tendsto (fun n => bandSlope (κ n) M t (duration α n)) atTop (𝓝 (g/(4*π))) := by
  have hp := (tendsto_const_nhds (x:=t*M)).rpow h.tau_zero
    (Or.inl (mul_pos ht hM).ne')
  have hi := (h.parameter.mul hp).div_const (4*π)
  simpa only [bandSlope,Real.rpow_zero,mul_one] using hi

include D in
lemma summed_mass (m : ℕ) :
    Tendsto (fun n => ∑ j ∈ Finset.range (countBlocks (duration α n)),
      localMass (α n) (κ n) t M K b m j) atTop (𝓝 (limitMass g K b m)) := by
  simp only [duration,localMass,mass_mesh D.horizon D.cap_pos,limitMass]
  exact tendsto_finsetSum _ fun i _ =>
    (((((h.slope D.horizon D.cap_pos).pow (i+1)).const_mul (Positive.d (i+1))).mul_const
      (exp (-(2*b))^(i+1))).const_mul (4*π)).mul
      ((mesh_limit (decayOrder_pos D.width.le i)).comp h.tau_right)

include D in
lemma top_mass (m : ℕ) :
    Tendsto (fun n => totalMass m (localLambda (α n) (κ n) t) M (duration α n) b)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n => zParam (localLambda (α n) (κ n) t) M (duration α n))
      atTop (𝓝 (g/(4*π))) := by
    refine (h.slope D.horizon D.cap_pos).congr fun n => ?_
    rw [bandSlope,Real.mul_rpow D.horizon.le D.cap_pos.le,localLambda,zParam,duration,mul_assoc]
  have hz : (0:ℝ) = ∑ _i ∈ Finset.range m, (0:ℝ) := by simp
  rw [hz]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  have he := (h.tau_zero.const_mul (4*π)).mul
    (((hs.pow (i+1)).const_mul (Positive.d (i+1))).mul_const (exp (-(2*b))^(i+1)))
  simpa only [strictMass,mul_zero,zero_mul] using he

end Approach
end NonlinearEW.Ordered
