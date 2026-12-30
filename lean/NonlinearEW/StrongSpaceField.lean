import NonlinearEW.StrongSpaceLoss
import NonlinearEW.StrongSpaceDense
import NonlinearEW.StrongSpaceProjection
import NonlinearEW.StrongSpaceTight
import NonlinearEW.SobolevMild

/-!
# Localized positive-strength approximants with trace domination
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β b L κ G ρ t T M r e : ℝ}
open NonlinearEW.Ordered NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat masked maskedSpatial evolve
variable {v : ℝ} {φ : Cutoff Space2}

lemma dominated (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hb : 0 < b) (hL : b ≤ L)
    (hr : 0 < r) {X : Ω → H^{-r}(Space2)}
    (hX : Version P φ (centered N α β b L t) X) :
    Dominated P (heatInput hr φ H.pos) X (ENNReal.ofReal (budget G ρ * (κ * (2-α)))) := by
  refine ⟨hX.meas, fun A => ?_⟩
  obtain ⟨ψ,ht⟩ := dense_tests A
  exact extend_variance hX.meas ht ENNReal.ofReal_ne_top
    fun n => centered_variance hN H hb hL hr hX (ψ n)

lemma dominated_field (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hr : 0 < r) (hv : Range v r) (hv' : v < e)
    (hs : κ * (2 - α) / fluctScale α β ^ 2 ≤ 2)
    {X : Ω → H^{-r}(Space2)} (hX : Version P φ (mild N α β H.pos) X) :
    ∃ Y : Ω → H^{-r}(Space2),
      Dominated P (heatInput hr φ H.pos) Y (ENNReal.ofReal (budget G ρ * 2)) ∧
      eLpNorm (X - Y) 1 P ≤
        lossConstant hv φ * (pointBound G ρ T α v e * ‖(fluctScale α β)⁻¹‖ₑ) := by
  obtain ⟨b,hb,hL,E,hE,he⟩ := loss_version hN H hv hv' φ
  have hσ := fluctScale_pos H.alpha H.upper H.coupling
  have hx := (mild_iff hN H.alpha H.coupling.le H.pos).mp hX
  have hz : Version P φ (centered N α β b L t) (fun ω => fluctScale α β • X ω - E ω) := by
    refine ((hx.smul _).sub hE).density_congr (ae_of_all _ fun ω => ae_of_all _ fun x => ?_)
    simp only [normalized,field,loss,centered,←mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]
    ring
  have hy := (dominated hN H hb hL hr hz).smul (fluctScale α β)⁻¹
  refine ⟨_,hy.mono ?_,?_⟩
  · rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hσ.le),←ENNReal.ofReal_pow (inv_nonneg.mpr hσ.le),
      ←ENNReal.ofReal_mul' (sq_nonneg _),inv_pow,mul_assoc,←div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs (budget_pos G ρ).le)
  rw [eLpNorm_one_eq_lintegral_eNorm (hX.meas.sub hy.meas).aestronglyMeasurable]
  simp only [Pi.sub_apply,smul_sub,inv_smul_smul₀ hσ.ne',sub_sub_cancel,eNorm_smul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  exact (mul_le_mul_right he _).trans_eq (by ac_rfl)

end NonlinearEW.StrongSpace
