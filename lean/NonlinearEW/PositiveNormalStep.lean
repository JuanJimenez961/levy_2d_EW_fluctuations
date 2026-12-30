import NonlinearEW.PositiveNormalStein

/-!
# One independent summand in the Stein equation
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {ι : Type*} {Z : ι → Ω → ℝ} {f : ℝ → ℝ} {ε : ℝ}

namespace Aux
variable {s : ℝ} {F D : ℝ → ℝ} (h : Aux s f F D)
include h

theorem D_int (hY : Measurable Y) : Integrable (fun ω => D (Y ω)) P :=
  (integrable_const (c/s)).mono' ((h.derivative.comp hY).aestronglyMeasurable)
    (ae_of_all _ fun _ => h.boundD _)

omit [IsProbabilityMeasure P] in
theorem XF_int (hX : Integrable X P) (hY : Measurable Y) :
    Integrable (fun ω => X ω * F (Y ω)) P :=
  hX.mul_bdd (h.meas.comp hY).aestronglyMeasurable (ae_of_all _ fun _ => h.bound _)

omit [IsProbabilityMeasure P] in
theorem XD_int (hX : Integrable X P) (hY : Measurable Y) :
    Integrable (fun ω => X ω * D (Y ω)) P :=
  hX.mul_bdd (h.derivative.comp hY).aestronglyMeasurable (ae_of_all _ fun _ => h.boundD _)

theorem step_eq (hX : Centered P X) (hY : Measurable Y) (hI : IndepFun X Y P) :
    (∫ ω, remainder F D (v P X) (X ω) (Y ω) ∂P) =
      v P X * (∫ ω, D (Y ω + X ω) ∂P) - ∫ ω, X ω * F (Y ω + X ω) ∂P := by
  have hF : (∫ ω, X ω * F (Y ω) ∂P) = 0 :=
    ((hI.comp measurable_id h.meas).integral_mul_eq_mul_integral hX.int.1
      (h.meas.comp hY).aestronglyMeasurable).trans (by simp [hX.zero])
  have hD : (∫ ω, X ω ^ 2 * D (Y ω) ∂P) = v P X * ∫ ω, D (Y ω) ∂P :=
    (hI.comp (measurable_id.pow_const (2:ℕ)) h.derivative).integral_mul_eq_mul_integral
      hX.second.1 (h.derivative.comp hY).aestronglyMeasurable
  have he (ω : Ω) : remainder F D (v P X) (X ω) (Y ω) =
      (v P X * D (Y ω + X ω) - X ω * F (Y ω + X ω)) +
      (X ω * F (Y ω) + X ω ^ 2 * D (Y ω)) - v P X * D (Y ω) := by
    unfold remainder; ring
  have hm : Measurable fun ω => Y ω + X ω := hY.add hX.meas
  have h₁ : Integrable (fun ω => v P X * D (Y ω + X ω) - X ω * F (Y ω + X ω)) P :=
    ((h.D_int hm).const_mul _).sub (h.XF_int hX.int hm)
  have h₂ := (h.XF_int hX.int hY).fun_add (h.XD_int hX.second hY)
  simp_rw [he]
  rw [integral_sub (h₁.fun_add h₂) ((h.D_int hY).const_mul _),
    integral_add h₁ h₂,integral_sub ((h.D_int hm).const_mul _) (h.XF_int hX.int hm),
    integral_add (h.XF_int hX.int hY) (h.XD_int hX.second hY),hF,hD,integral_const_mul,
    integral_const_mul]
  ring

theorem step_bound (hε : 0 < ε) (hX : Centered P X) (hY : Measurable Y)
    (hI : IndepFun X Y P) :
    |ε * s^2 * (v P X * (∫ ω, D (Y ω + X ω) ∂P) - ∫ ω, X ω * F (Y ω + X ω) ∂P)| ≤
      2*c * (ε^2 * v P X + q P X) := by
  have h₁ := ((integrable_const (ε^2)).fun_add hX.second).const_mul (v P X)
  have h₂ := (hX.second.const_mul (ε^2)).fun_add hX.fourth
  have hi := (h₁.fun_add h₂).const_mul c
  let R (ω : Ω) := ε*s^2 * remainder F D (v P X) (X ω) (Y ω)
  have hm : Measurable R := by
    have := h.meas
    have := h.derivative
    have hx := hX.meas
    unfold R remainder
    fun_prop
  have hR : Integrable R P := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => h.remainder_bound hε (v_nn _ _) (X ω) (Y ω))
  rw [← h.step_eq hX hY hI,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ((integral_mono hR.abs hi
    (fun ω => h.remainder_bound hε (v_nn _ _) (X ω) (Y ω))).trans ?_)
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,
    integral_add (integrable_const _) hX.second,integral_const,probReal_univ,
    one_smul,integral_add (hX.second.const_mul _) hX.fourth,integral_const_mul]
  have hc := c_pos
  change c * (v P X * (ε^2+v P X) + (ε^2*v P X + q P X)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hX.v_sq_le_q hc.le]

end Aux
end NonlinearEW.Positive.Normal
