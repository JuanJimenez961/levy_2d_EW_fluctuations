import NonlinearEW.ExpansionRemoval
import NonlinearEW.OrderedTestLimit
import NonlinearEW.CutoffUniform

/-! Convergence of the spatial average at fixed upper cutoff. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)

def truncated (N : Kernel Ω Z) (α β b : ℝ) (ω : Ω) :=
  (∫ x, D.h x * (flat.bandLimit N α β b (D.t,x) ω - 1)) / fluctScale α β

def bandSequence (N : Kernel Ω Z) (α β b : ℝ) (n : ℕ) :=
  Y D N α β (Cutoff.level b n) b

lemma truncated_meas (N : Kernel Ω Z) [IsSFiniteKernel N] (α β b : ℝ) :
    Measurable (truncated D N α β b) := by
  have hm : Measurable (uncurry fun x ω => flat.bandLimit N α β b (D.t,x) ω - 1) :=
    (flat.bandLimit_meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).sub_const _
  exact (Ordered.test_meas D.measurable hm).div_const _

lemma deviation {X : Ω → ℝ} (hi : Integrable X P) (h : ∀ ω, 0 ≤ X ω)
    (he : (∫ ω, X ω ∂P) = 1) : (∫⁻ ω, ‖X ω - 1‖ₑ ∂P) ≤ 2 := by
  refine (lintegral_mono fun _ => eNorm_sub_le).trans ?_
  simp only [eNorm_one,lintegral_add_right _ measurable_const,lintegral_const,
    measure_univ,mul_one,Real.eNorm_eq_ofReal (h _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h),he]
  norm_num

include hN hα h₂ hβ in
theorem observed_limit (hb : 0 < b) :
    Tendsto (fun n => eLpNorm (bandSequence D N α β b n - truncated D N α β b) 1 P)
      atTop (𝓝 0) := by
  let U := fun n x ω => flat.bandAt N α β (Cutoff.level b n) b (D.t,x) ω - 1
  let V := fun x ω => flat.bandLimit N α β b (D.t,x) ω - 1
  have hu (n : ℕ) : Measurable (uncurry (U n)) :=
    (flat.bandAt_meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).sub_const _
  have hv : Measurable (uncurry V) :=
    (flat.bandLimit_meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).sub_const _
  have hp := mid_left h₂
  have hp' := mid_right h₂
  have h₁ := Cutoff.one_le (hα.trans hp)
  have hU (n : ℕ) (x : Space 2) : (∫⁻ ω, ‖U n x ω‖ₑ ∂P) ≤ 2 := by
    have hn := Cutoff.level_pos hb n
    have hn' := Cutoff.level_le hb.le n
    have hi := (flat.bandAt_memLp hN hα hβ.le hn hn' hp hp' (D.t,x) D.ht.le).integrable h₁
    refine deviation hi (fun _ => ENNReal.toReal_nonneg) ?_
    rw [flat.bandAt_mean hN hα hβ.le hn hn' (D.t,x) D.ht.le]
    exact ENNReal.toReal_one
  have hV (x : Space 2) : (∫⁻ ω, ‖V x ω‖ₑ ∂P) ≤ 2 := by
    have hi := (flat.bandLimit_memLp hN hα hβ.le hb hp hp' (D.t,x) D.ht.le).integrable h₁
    refine deviation hi (flat.bandLimit_nonneg _) ?_
    rw [flat.bandLimit_mean hN hα hβ.le hb hp hp' (D.t,x) D.ht.le]
    exact ENNReal.toReal_one
  have he (x : Space 2) :
      Tendsto (fun n => ∫⁻ ω, ‖U n x ω - V x ω‖ₑ ∂P) atTop (𝓝 0) := by
    have ht : Tendsto (Cutoff.level b) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨Cutoff.level_zero _,Eventually.of_forall (Cutoff.level_pos hb)⟩
    refine ((flat.band_l1 hN hα hβ.le hb hp hp' (D.t,x) D.ht.le).comp ht).congr ?_
    intro n
    dsimp only [comp_apply]
    rw [eLpNorm_one_eq_lintegral_eNorm
      (((flat.bandAt_at _).sub (flat.bandLimit_at _)).aestronglyMeasurable)]
    simp only [Pi.sub_apply,U,V,sub_sub_sub_cancel_right]
  have hf : Ordered.testMass (fun _ => 2) D.t D.h ≠ ∞ := by
    rw [Ordered.testMass,lintegral_mul_const' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_ne_top D.integrable.hasFiniteIntegral.ne ENNReal.ofNat_ne_top
  have hl := Ordered.test_limit D.measurable hf hu hv hU hV he
  have hs := ENNReal.Tendsto.const_mul (a:=‖(fluctScale α β)⁻¹‖ₑ) hl (.inr eNorm_ne_top)
  rw [mul_zero] at hs
  refine hs.congr ?_
  intro n
  rw [← eLpNorm_const_smul]
  congr 1
  funext ω
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,bandSequence,Y,truncated,Ordered.test,U,V,
    div_eq_mul_inv,sub_mul,mul_comm (fluctScale α β)⁻¹]

end NonlinearEW.Sharp.Expansion
