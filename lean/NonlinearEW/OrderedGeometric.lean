import NonlinearEW.OrderedLogVariance

/-!
# Summing the variance on the logarithmic mesh

Use the first ceil(τ⁻²) blocks. The last retained logarithmic lag
diverges and the geometric sum at each fixed order can be evaluated
without a Riemann sum estimate.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (A C U radius critical subcritical strictMass totalMass zParam
  fromLog fixedUpper)
open Real
variable {z g G ρ τ t b K α κ M : ℝ} {m n i j J : ℕ}

def countBlocks (τ : ℝ) := ⌈τ⁻¹ ^ 2⌉₊

def mesh (r τ : ℝ) := τ * ∑ j ∈ Finset.range (countBlocks τ), exp (-(r*τ)) ^ j

lemma count_scale : Tendsto (fun τ : ℝ => (countBlocks τ:ℝ) * τ) (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hp : 0 < τ := hτ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (τ⁻¹^2)) hp.le)
  exact le_of_eq (by field_simp)

lemma mesh_tail {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℝ => exp (-(r*τ)) ^ countBlocks τ) (𝓝[>] 0) (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (count_scale.const_mul_atTop hr))
  refine he.congr fun τ => ?_
  rw [← Real.exp_nat_mul]
  simp only [comp_apply]
  ring_nf

lemma mesh_factor {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℝ => τ / (1 - exp (-(r*τ)))) (𝓝[>] 0) (𝓝 r⁻¹) := by
  have hd : HasDerivAt (fun u : ℝ => 1 - exp (-(r*u))) r 0 := by
    have hh := (((hasDerivAt_id' (0:ℝ)).const_mul r).neg.exp).const_sub 1
    simpa using hh
  have he := hd.tendsto_slope_zero.inv₀ hr.ne'
  have hs : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  refine (he.mono_left hs).congr fun τ => ?_
  simp only [smul_eq_mul,zero_add,mul_zero,neg_zero,Real.exp_zero,sub_self,sub_zero,
    mul_inv,inv_inv,div_eq_mul_inv]

theorem mesh_limit {r : ℝ} (hr : 0 < r) : Tendsto (mesh r) (𝓝[>] 0) (𝓝 r⁻¹) := by
  have hi := (mesh_factor hr).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (mesh_tail hr))
  rw [sub_zero,mul_one] at hi
  refine hi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hp : 0 < τ := hτ
  have he : exp (-(r*τ)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hp))
  rw [mesh,geom_sum_eq he.ne]
  rw [show exp (-(r*τ))-1 = -(1-exp (-(r*τ))) by ring,div_neg]
  ring

def decayOrder (K : ℝ) (i : ℕ) := (K+1) * ((i:ℝ)+1)
def bandSlope (κ M t τ : ℝ) := κ * (t*M) ^ τ / (4*π)

lemma decayOrder_pos (hK : 0 ≤ K) (i : ℕ) : 0 < decayOrder K i := by
  unfold decayOrder
  positivity

theorem local_power (ht : 0 < t) (hM : 0 < M) (α κ K : ℝ) (i j : ℕ) :
    zParam (localLambda α κ (scaleAt t K j)) M (2-α) ^ (i+1) =
      bandSlope κ M t (2-α) ^ (i+1) * exp (-(decayOrder K i * (2-α))) ^ j := by
  have hh : zParam (localLambda α κ (scaleAt t K j)) M (2-α) =
      bandSlope κ M t (2-α) * exp ((-(K+1)*j)*(2-α)) := by
    rw [zParam,bandSlope,localLambda,scaleAt,Real.mul_rpow ht.le (Real.exp_pos _).le,
      Real.mul_rpow ht.le hM.le,Real.exp_mul (-(K+1)*j)]
    ring
  rw [hh,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  simp only [decayOrder,Nat.cast_add,Nat.cast_one]
  ring_nf

theorem mass_mesh (ht : 0 < t) (hM : 0 < M) (α κ K b : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (countBlocks (2-α)),
      totalMass m (localLambda α κ (scaleAt t K j)) M (2-α) b) =
      ∑ i ∈ Finset.range m, (4*π) * (Positive.d (i+1) *
        bandSlope κ M t (2-α) ^ (i+1) * exp (-(2*b)) ^ (i+1)) *
          mesh (decayOrder K i) (2-α) := by
  unfold totalMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mesh,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [strictMass,local_power ht hM]
  ring

end NonlinearEW.Ordered
