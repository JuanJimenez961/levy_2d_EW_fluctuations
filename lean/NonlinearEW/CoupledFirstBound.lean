import NonlinearEW.CoupledFirstScale

/-! # Fixed-row comparison on the original probability space -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}

theorem l1_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (hα : 1 < α) (g : Control T B.val H U) (ht : 0 ≤ T)
    (hB : supported T B) (hX : IsIntegral B α N P X) (J : ℕ) [NeZero J] :
    (∫ ω, |restricted hN h g ht 1 J ω - X ω| ∂P) ≤ loss B α β κ L b := by
  let R := smallIntegral hN B T hα h.upper (cap_pos h)
  let S := smallIntegral hN B T hα h.upper (cutoff_pos hα h.upper)
  let Y := normalizer α β κ • R - noiseScale α • S
  let Z₁ := signedCut B α N (Stein.cutoff α)
  have he : (fun ω => restricted hN h g ht 1 J ω - X ω) =ᵐ[P]
      fun ω => Y ω - Z₁ ω := by
    filter_upwards [restricted_eq hN h hα g ht hB J,Lp.coeFn_sub
      (normalizer α β κ • R) (noiseScale α • S),Lp.coeFn_smul (normalizer α β κ) R,
      small_eq hN hB hα h.upper (cutoff_pos hα h.upper) hX] with ω hr hy hu hx
    change restricted hN h g ht 1 J ω - X ω =
      (normalizer α β κ • R - noiseScale α • S) ω - signedCut B α N (Stein.cutoff α) ω
    change (noiseScale α • S) ω = X ω - signedCut B α N (Stein.cutoff α) ω at hx
    rw [hy,Pi.sub_apply,hu,hx,hr,Pi.smul_apply,smul_eq_mul]
    unfold R
    ring
  have hi := ((Lp.memLp Y).integrable (by norm_num)).abs
  have hj : Integrable (fun ω => |Z₁ ω|) P :=
    (Stein.cut_int B hN hα (cutoff_pos hα h.upper)).abs
  have hi' := (((restricted_centered hN h g ht 1 J).int).sub hX.int).abs
  calc
    _ ≤ ∫ ω, (|Y ω| + |Z₁ ω|) ∂P := by
      refine integral_mono_ae hi' (hi.add hj) ?_
      filter_upwards [he] with ω hω
      exact (congrArg abs hω).trans_le (abs_sub _ _)
    _ = (∫ ω, |Y ω| ∂P) + (∫ ω, |Z₁ ω| ∂P) := integral_add hi hj
    _ ≤ _ := add_le_add ((l1_le_l2 Y).trans_eq (norm_difference hN h hα hB))
      (tail_bound hN B hα h.upper)

theorem eLpNorm_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (hα : 1 < α) (g : Control T B.val H U) (ht : 0 ≤ T)
    (hB : supported T B) (hX : IsIntegral B α N P X) (J : ℕ) [NeZero J] :
    eLpNorm (restricted hN h g ht 1 J - X) 1 P ≤ ENNReal.ofReal (loss B α β κ L b) := by
  have hi := (restricted_centered hN h g ht 1 J).int.sub hX.int
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  exact ENNReal.ofReal_le_ofReal (l1_bound hN h hα g ht hB hX J)

end NonlinearEW.CoupledFirst
