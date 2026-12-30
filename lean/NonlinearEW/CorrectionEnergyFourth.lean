import NonlinearEW.CorrectionEnergyRvar

/-!
# The fourth moment at zero lower cutoff

A uniform estimate for the finite-band approximants passes to the
second integral by lower semicontinuity of the fourth moment in L².
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable (D : Flat.Probe) {M : ℝ}

section
variable {α β C : ℝ} (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma Approximation.fourth_bound {V : ℕ → Ω → ℝ} {X : Ω → ℝ}
    (H : Approximation P V X) (hC : 0 ≤ C)
    (hv : ∀ n, (∫⁻ ω, ‖V n ω‖ₑ ^ 4 ∂P) ≤ ENNReal.ofReal C) :
    Integrable (fun ω => X ω ^ 4) P ∧ (∫ ω, X ω ^ 4 ∂P) ≤ C := by
  let W (n : ℕ) := (H.terms n).toLp (V n)
  have ht : Tendsto W atTop (𝓝 (H.mem.toLp X)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm W X H.mem).mpr
    exact H.conv.congr' (Eventually.of_forall fun n =>
      eLpNorm_congr_ae ((H.terms n).coeFn_toLp.symm.sub (EventuallyEq.rfl)))
  have he : (∫⁻ ω, ‖H.mem.toLp X ω‖ₑ ^ 4 ∂P) ≤ ENNReal.ofReal C := by
    refine Positive.Moment.fourth_closed ht (fun n => le_trans ?_ (hv n))
    exact le_of_eq (lintegral_congr_ae ((H.terms n).coeFn_toLp.mono fun _ h =>
      congrArg (fun x : ℝ => ‖x‖ₑ ^ 4) h))
  have hh := even_bound (Lp.stronglyMeasurable (H.mem.toLp X)).measurable
    (show Even 4 by decide) hC he
  have ha : (fun ω => H.mem.toLp X ω ^ 4) =ᵐ[P] fun ω => X ω ^ 4 :=
    H.mem.coeFn_toLp.mono fun _ h => congrArg (· ^ 4) h
  exact ⟨hh.1.congr ha,(integral_congr_ae ha.symm).trans_le hh.2⟩

variable [IsProbabilityMeasure P] {N : Kernel Ω Z} [IsSFiniteKernel N]
  (hN : SatisfiesMecke N P (intensity 2 α))

include hα h₂ hβ hM hN

theorem second_fourth_bound (hs : M * fluctScale α β ≤ 1) :
    Integrable (fun ω => second D P N α β (ceiling α M) (gap α) ω ^ 4) P ∧
    (∫ ω, second D P N α β (ceiling α M) (gap α) ω ^ 4 ∂P) ≤
      fourthCost (kernelCost D M * cost α β (mid α) D.t)
        (sideCost D M * cost α β (mid α) D.t) (D.bound * gap α) := by
  have hw := cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le
  have hx := mul_nonneg (kernelCost_nn D (zero_le_one.trans hM)) hw
  have hu := mul_nonneg (sideCost_nn D M) hw
  have hv := mul_nonneg (bound_nn D) (gap_pos h₂).le
  have hb : 0 < ceiling α M := mul_pos (zero_lt_one.trans_le hM) (cutoff_pos hα h₂)
  have hmax := Sharp.ceiling_le hα h₂ hβ hs
  refine (second_approximation D hα h₂ hβ hM hN).fourth_bound (fourthCost_nn hx hu) ?_
  intro n
  have ha := Cutoff.level_pos hb n
  have hl := Cutoff.level_le hb.le n
  have hk := kept_pair D hα h₂ hβ ha hl (gap α)
  have he := kept_energy D hα h₂ hβ ha hl hM le_rfl (gap_pos h₂) (gap_bound hα h₂).1 hmax
  exact fourth hN hk hx hu hv he
    (kept_sides D hα h₂ hβ ha hl hM le_rfl (gap_pos h₂) (gap_bound hα h₂).1 hmax)
    (kept_bound D hα h₂ hβ ha.le _ (gap_pos h₂))

end

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include hN ha hb hβ h hg hM

/-- The fourth moment in (Rfour), for every sequence of positive
couplings in the weak regime. -/
theorem second_fourth_limit :
    Tendsto (fun n => (∫ ω, second D (P n) (N n) (α n) (β n)
        (ceiling (α n) M) (gap (α n)) ω ^ 4 ∂P n) /
      g (α n) (strength (α n) (β n))) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => M * fluctScale (α n) (β n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (scale_limit hb h hg).const_mul M
  have hδ : Tendsto (fun n => gap (α n)) atTop (𝓝 0) := by
    simpa only [gap,sub_self,Real.sqrt_zero] using! (h.const_sub 2).sqrt.sqrt
  have hf := factor_limit h D.ht
  have hk := hf.const_mul (kernelCost D M)
  have hu := hf.const_mul (sideCost D M)
  have hv := ((((hk.pow 2).add ((hu.mul hk).const_mul 2)).mul hg).add
    (((hδ.const_mul D.bound).pow 2).mul hk)).const_mul (80^2)
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] at hv
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hv
  · exact div_nonneg (integral_nonneg fun _ => by positivity)
      (g_pos (hb n) (strength_pos (ha n) (hβ n))).le
  filter_upwards [hs.eventually_le_const zero_lt_one,
    beta_small ha (strength_limit hb h hg)] with n hn hy
  rw [div_le_iff₀ (g_pos (hb n) (strength_pos (ha n) (hβ n)))]
  refine (second_fourth_bound D (ha n) (hb n) (hβ n) hM (hN n) hn).2.trans_eq ?_
  rw [fourthCost,cost_eq (hβ n) hy]
  ring

end NonlinearEW.Sharp.Expansion
