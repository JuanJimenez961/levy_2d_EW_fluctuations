import NonlinearEW.OrderedHeat

/-!
# Expansion of the positive PAM solution into ordered compensated integrals

For any harmonic profile and any mark law with finite first mass, the
remainder after the first n levels has a factorial L¹ bound. The proof
uses the mild equation and a fresh compensated integration of the previous
remainder. It does not use square integrability of the heat products.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

def remainder (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (m : Env (Fin d → ℝ)) :=
  profileVersion α w s g c q m - ∑ j ∈ Finset.range n, term α w s g j q m

lemma measurable_remainder (hw : Measurable w) (hg : Measurable g) (s α c : ℝ) (n : ℕ) :
    Measurable (uncurry (remainder α w s g c n)) :=
  (measurable_profileVersion α hw s c hg).sub
    (Finset.measurable_sum _ fun j _ => measurable_term hw hg s α j)

lemma remainder_past (q : ℝ × (Fin d → ℝ)) (z : Atom (Fin d → ℝ)) (m : Env (Fin d → ℝ))
    (hz : q.1 ≤ z.1) :
    remainder α w s g c n q (m + Measure.dirac z) = remainder α w s g c n q m := by
  simp only [remainder,profileVersion_add_dirac α w s g c q z m hz,term_past q z m hz]

lemma term_link_integrable (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume s g) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (j : ℕ) (q : ℝ × (Fin d → ℝ)) (hf : g q ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun z => fieldLink w s q (term α w s g j) z (N ω)) (N ω) ∧
      Integrable (fun z => fieldLink w s q (term α w s g j) z (N ω)) (intensity d α) := by
  rw [← heat_step]
  have hF := measurable_heatKernel_at hw hg.measurable s (j+1) q
  exact ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ)
    (measurable_step hF) (by simp) predictable_step
    (step_finite hN hF (heat_integrable hw hg hm (j+1) q hf))

lemma profile_link_integrable (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (q : ℝ × (Fin d → ℝ)) (hf : g q ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun z => fieldLink w s q (profileVersion α w s g c) z (N ω)) (N ω) ∧
      Integrable (fun z => fieldLink w s q (profileVersion α w s g c) z (N ω)) (intensity d α) := by
  refine ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink hw s q (measurable_profileVersion α hw s c hg.measurable))
    (by simp) (isPredictableFun_fieldLink w s q (profileVersion_add_dirac α w s g c)) ?_
  have h := lintegral_profile_link hN hw hg hc hm q
  have hn := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=c)) hf)
    (ENNReal.ofReal_ne_top (r:=q.1-s))
  refine ne_top_of_le_ne_top (h.trans_ne hn) (lintegral_mono_ae ?_)
  filter_upwards [ae_finitize_eq hN] with ω hw
  refine lintegral_mono fun z => ?_
  simp only [fieldLink,profileVersion,hw,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le

lemma remainder_step (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (hf : g q ≠ ∞) :
    ∀ᵐ ω ∂P, remainder α w s g c (n+1) q (N ω) =
      compInt (fieldLink w s q (remainder α w s g c n)) (intensity d α) (N ω) := by
  let J := fieldLink w s q (profileVersion α w s g c)
  let K := term α w s g
  let F := fun j => fieldLink w s q (K j)
  let R := fieldLink w s q (remainder α w s g c n)
  have hU := ae_compInt_profile hN hw hg hc hm q hq hf
  have hJ := profile_link_integrable hN hw hg hc hm q hf
  have hF := ae_all_iff.mpr (fun j => term_link_integrable hN hw hg hm j q hf)
  filter_upwards [hU,hJ,hF,ae_finitize_eq hN] with ω hu hj hf' hn
  let m := N ω
  let μ := intensity d α
  have hrec (j : ℕ) : K (j+1) q m = compInt (F j) μ m := by
    dsimp only [K,m,term]
    rw [I_succ,heat_step,hn]
  have hv : profileVersion α w s g c q m - K 0 q m = compInt J μ m := by
    unfold profileVersion
    rw [show finitize μ m = m from hn]
    exact hu.symm
  have hR (z : Atom (Fin d → ℝ)) : R z m = J z m - ∑ j ∈ Finset.range n, F j z m := by
    simp only [R,J,F,K,fieldLink,remainder,mul_sub,Finset.mul_sum]
  have hint (ν : Measure (Atom (Fin d → ℝ))) (h₁ : Integrable (fun z => J z m) ν)
      (h₂ : ∀ j ∈ Finset.range n, Integrable (fun z => F j z m) ν) :
      (∫ z, R z m ∂ν) = (∫ z, J z m ∂ν) - ∑ j ∈ Finset.range n, ∫ z, F j z m ∂ν := by
    simp_rw [hR]
    rw [integral_sub h₁ (integrable_finsetSum _ h₂),integral_finsetSum _ h₂]
  change profileVersion α w s g c q m - (∑ j ∈ Finset.range (n+1), K j q m) = compInt R μ m
  rw [Finset.sum_range_succ',add_comm _ (K 0 q m),← sub_sub,hv]
  simp_rw [hrec,compInt]
  rw [hint m hj.1 (fun j _ => (hf' j).1),hint μ hj.2 (fun j _ => (hf' j).2),
    Finset.sum_sub_distrib]
  ring

theorem remainder_bound (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hf : ∀ q, s ≤ q.1 → g q ≠ ∞) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ‖remainder α w s g c n q (N ω)‖ₑ ∂P) ≤ timeMass s (2*c) n q.1 * g q := by
  induction n generalizing q with
  | zero =>
    simp only [timeMass,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul]
    refine le_trans (lintegral_mono_ae ?_)
      (lintegral_sol heat w s g hN isTransitionDensity_heat hw hg hc hm q hq).le
    filter_upwards [ae_finitize_eq hN] with ω hn
    simp only [remainder,Finset.range_zero,Finset.sum_empty,sub_zero,profileVersion,hn,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  | succ n ih =>
    let R := remainder α w s g c n
    let H := fieldLink w s q R
    have he := remainder_step hN hw hg hc hm n q hq (hf q hq)
    have hR := measurable_remainder hw hg.measurable s α c n
    have hH : Measurable (uncurry H) := measurable_fieldLink hw s q hR
    have hm' : Measurable (uncurry fun ω z => ‖H z (N ω)‖ₑ) :=
      ((measurable_comp_kernel (N:=N) hH).comp measurable_swap).eNorm
    refine (lintegral_congr_ae (he.mono fun _ h => congrArg (fun x : ℝ => ‖x‖ₑ) h)).le.trans
      ((lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ) hH (by simp)
        (isPredictableFun_fieldLink _ _ _ remainder_past)).trans ?_)
    rw [lintegral_lintegral_swap hm'.aemeasurable]
    refine le_trans (b:=2 * ∫⁻ z, link heat w s q z *
      (timeMass s (2*c) n z.1 * g (z.1,z.2.1)) ∂intensity d α)
      (mul_le_mul' le_rfl (lintegral_mono ?_)) ?_
    · intro z
      by_cases hz : s < z.1
      · have hmR : Measurable fun ω => ‖R (z.1,z.2.1) (N ω)‖ₑ :=
          (hR.comp (measurable_const.prodMk N.measurable)).eNorm
        simp only [H,fieldLink,eNorm_mul]
        rw [lintegral_const_mul _ hmR,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact mul_le_mul' ENNReal.ofReal_toReal_le (ih (z.1,z.2.1) hz.le)
      · simp [H,fieldLink,link,hz]
    · rw [link_mass hw hg hm n q (2*c),timeMass,pow_succ' (ENNReal.ofReal (2*c)),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
      exact le_of_eq (by ring)

/-- The explicit L¹ truncation estimate for the ordered expansion. -/
theorem expansion_error (hN : SatisfiesMecke N P (intensity d α)) (hw : Measurable w)
    (hg : IsHarmonic heat volume s g) (hc : 0 ≤ c) (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c)
    (hf : ∀ q, s ≤ q.1 → g q ≠ ∞) (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) :
    (∫⁻ ω, ‖(sol heat w s g c (N ω) q).toReal -
      ∑ j ∈ Finset.range n, I (intensity d α) j q.1 (heatKernel w s g j q) (N ω)‖ₑ ∂P) ≤
        ENNReal.ofReal ((2*c*(q.1-s))^n / n.factorial) * g q := by
  have h := remainder_bound hN hw hg hc hm hf n q hq
  rw [timeMass_eq (mul_nonneg (by norm_num) hc) hq] at h
  refine le_trans (lintegral_congr_ae ?_).le h
  filter_upwards [ae_finitize_eq hN] with ω hn
  simp only [remainder,term,profileVersion,hn]

end NonlinearEW.Ordered
