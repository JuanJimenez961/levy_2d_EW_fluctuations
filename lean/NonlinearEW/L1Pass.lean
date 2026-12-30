import NonlinearEW.PAMTestLimit

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


/-- A fixed cost valid at every lower cutoff persists in the L¹ limit. -/
theorem pass {X Y : Ω → ℝ} {X' Y' : ℕ → Ω → ℝ}
    (hX : Tendsto (fun k => eLpNorm (X' k - X) 1 P) atTop (𝓝 0))
    (hY : Tendsto (fun k => eLpNorm (Y' k - Y) 1 P) atTop (𝓝 0))
    {A : ℝ} {B : ℝ≥0∞} (h : ∀ k, eLpNorm (X' k - A • Y' k) 1 P ≤ B) :
    eLpNorm (X - A • Y) 1 P ≤ B := by
  have hy := ENNReal.Tendsto.const_mul (a:=‖A‖ₑ) hY (Or.inr eNorm_ne_top)
  have ht := ((tendsto_const_nhds (x:=B)).add hy).add hX
  rw [mul_zero,add_zero,add_zero] at ht
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro k
  have he : X - A • Y = ((X' k - A • Y' k) + A • (Y' k - Y)) - (X' k - X) := by
    rw [smul_sub]; abel
  rw [he, ← eLpNorm_const_smul]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add
    ((eLpNorm_add_le le_rfl).trans (add_le_add (h k) le_rfl)) le_rfl)

theorem normalized_l1 {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {A B : ℝ} (ha : 0<A) (hb : 0≤B) (h : eLpNorm (X - A • Y) 1 P ≤ ENNReal.ofReal B) :
    ∫ ω, |X ω / A - Y ω| ∂P ≤ B/A := by
  let F := X - A • Y
  have hf : Measurable F := hx.sub (hy.const_smul A)
  have he (ω : Ω) : |X ω / A - Y ω| = |F ω| / A := by
    have hw : X ω / A - Y ω = F ω / A := by
      dsimp only [F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [sub_div, mul_div_cancel_left₀ _ ha.ne']
    rw [hw,abs_div,abs_of_pos ha]
  simp_rw [he]
  rw [integral_div, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => abs_nonneg (F ω)))
    hf.norm.aestronglyMeasurable]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at h
  have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal hb] using hw

theorem inverse_levels : Tendsto invLevel atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel, Eventually.of_forall invLevel_pos⟩

theorem inverse_le (β : ℝ) (k : ℕ) : invLevel k ≤ cutHeight β :=
  (antitone_nat_of_succ_le invLevel_anti (Nat.zero_le k)).trans
    ((show invLevel 0 ≤ 1 by simp [invLevel]).trans (height_ge β))

theorem eLpNorm_L1_limit {X : Ω → ℝ} {X' : ℕ → Ω → ℝ} (hx : Measurable X)
    (hx' : ∀ k, Measurable (X' k))
    (h : Tendsto (fun k => ∫⁻ ω, ‖X' k ω-X ω‖ₑ ∂P) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (X' k - X) 1 P) atTop (𝓝 0) := by
  refine h.congr (fun k => ?_)
  rw [eLpNorm_one_eq_lintegral_eNorm (((hx' k).sub hx).aestronglyMeasurable)]
  rfl

end White
end NonlinearEW
