import NonlinearEW.SobolevHeat

/-!
# Compatibility of spatial localization with the heat kernel

The exponential spatial envelope of a void-conditioned moment is
absorbed by part of the Gaussian decay. The remaining time singularity
is integrable at every order p below two.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.Hilbert

variable {T s A C r p : ℝ} {φ : Cutoff Space2}

lemma plane_dominates (y : Space 2) : ‖y‖ ≤ ‖toPlane y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (toPlane y))

lemma envelope_exp (ht : 0 < T) (hs : s ≤ T) (ha : 0 ≤ A) (y : Space 2) :
    envelope (2*T) (toPlane y) * Real.exp ((A + ‖y‖)*s) ≤
      Real.exp (A*T + 8*T^3) * envelope (4*T) (toPlane y) := by
  rw [envelope,envelope,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h : (A + ‖y‖)*s ≤ (A + ‖toPlane y‖)*T :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact plane_dominates y) ht.le)
  refine (add_le_add_right h _).trans ?_
  field_simp
  nlinarith [sq_nonneg (‖toPlane y‖ - 16*T^2)]

lemma heat_envelope_le (hr : 0 < r) (h : Bounded φ T C) (ht : 0 < T)
    (hp : 1 ≤ p) (ha : 0 ≤ A) (q : SpaceTime 2) :
    ‖heatObs hr φ T q‖^p * (2 * Real.exp ((A+‖q.2‖)*q.1)) ≤
      (2 * C^p * Real.exp (A*T+8*T^3)) * control T (-p/2) (4*T) q := by
  have hC := h.1
  have hp₀ := zero_lt_one.trans_le hp
  by_cases hq : q.1 ∈ Ioo 0 T
  case neg => simp [heatObs_zero hr φ T q hq,Real.zero_rpow hp₀.ne',control,timePower,hq]
  have hu := sub_pos.mpr hq.2
  have h₁ := Real.rpow_le_rpow (norm_nonneg _) (heat_norm_le hr h q) hp₀.le
  have h₂ := envelope_pos (2*T) (toPlane q.2)
  have h₃ := Real.rpow_le_self_of_le_one h₂.le (envelope_le (by positivity : 0 < 2*T) _) hp
  rw [control,timePower,ite_eq_left hq,Real.mul_rpow hC (by positivity),
    Real.mul_rpow (by positivity) h₂.le,← Real.rpow_mul hu.le,show -1/2*p = -p/2 by ring] at h₁
  rw [control,timePower,ite_eq_left hq]
  refine (mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity))) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_left (envelope_exp ht hq.2.le ha q.2)
    (by positivity : 0 ≤ 2*C^p*(T-q.1)^(-p/2))
  convert he using 1 <;> ring

theorem heat_envelope (hr : 0 < r) (φ : Cutoff Space2) (ht : 0 < T)
    (hp : 1 ≤ p) (hp₂ : p < 2) (ha : 0 ≤ A) :
    (∫⁻ q, ‖(heatInput hr φ ht).val q‖ₑ^p * spatialEnvelope 0 A q) < ∞ := by
  obtain ⟨C,h⟩ := exists_bound φ T
  have hi := (control_int ht (by linarith : -1 < -p/2) (by positivity : 0 < 4*T)).const_mul
    (2*C^p * Real.exp (A*T+8*T^3))
  refine lt_of_le_of_lt (lintegral_mono ?_)
    (hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral)
  intro q
  change ‖heatObs hr φ T q‖ₑ^p * spatialEnvelope 0 A q ≤ _
  dsimp only
  rw [spatialEnvelope,sub_zero,← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg
    (norm_nonneg _) (zero_lt_one.trans_le hp).le,← ENNReal.ofReal_mul (by positivity),
    Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((heat_envelope_le hr h ht hp ha q).trans (le_abs_self _))

end Planar
end NonlinearEW.Sobolev
