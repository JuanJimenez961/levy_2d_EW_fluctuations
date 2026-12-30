import NonlinearEW.OrderedPointLimit

/-!
# Spatial testing commutes with removal of the small jumps

A weighted first-moment argument treats an integrable test and an
integrable initial function in the same way. In particular the test
itself need not belong to L¹.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
variable {U : ℕ → (Fin 2 → ℝ) → Ω → ℝ} {V : (Fin 2 → ℝ) → Ω → ℝ}

def test (φ : (Fin 2 → ℝ) → ℝ) (V : (Fin 2 → ℝ) → Ω → ℝ) (ω : Ω) := ∫ x, φ x * V x ω

lemma test_meas (hφ : Measurable φ) (hv : Measurable (uncurry V)) :
    Measurable (test φ V) :=
  ((hφ.comp measurable_fst).mul hv).stronglyMeasurable.integral_prod_left'.measurable

theorem test_limit (hφ : Measurable φ) (hf : testMass g t φ ≠ ∞)
    (hu : ∀ n, Measurable (uncurry (U n))) (hv : Measurable (uncurry V))
    (hU : ∀ n x, (∫⁻ ω, ‖U n x ω‖ₑ ∂P) ≤ g (t,x))
    (hV : ∀ x, (∫⁻ ω, ‖V x ω‖ₑ ∂P) ≤ g (t,x))
    (he : ∀ x, Tendsto (fun n => ∫⁻ ω, ‖U n x ω - V x ω‖ₑ ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (test φ (U n) - test φ V) 1 P) atTop (𝓝 0) := by
  let f := fun n x ω => φ x * (U n x ω - V x ω)
  let r := fun n x => ∫⁻ ω, ‖f n x ω‖ₑ ∂P
  have hm (n) : Measurable (uncurry (f n)) := (hφ.comp measurable_fst).mul ((hu n).sub hv)
  have hR (n x) : r n x = ‖φ x‖ₑ * ∫⁻ ω, ‖U n x ω - V x ω‖ₑ ∂P := by
    simp only [r,f,eNorm_mul,lintegral_const_mul' _ _ eNorm_ne_top]
  have hlim (x) : Tendsto (fun n => r n x) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a:=‖φ x‖ₑ) (he x) (Or.inr eNorm_ne_top)
    rw [mul_zero] at h
    exact h.congr (fun n => (hR n x).symm)
  have hB (n x) : r n x ≤ 2 * (‖φ x‖ₑ * g (t,x)) := by
    rw [hR,two_mul,← mul_add]
    refine mul_le_mul' le_rfl ((lintegral_mono fun ω => eNorm_sub_le).trans ?_)
    have hm' : Measurable (fun ω => ‖V x ω‖ₑ) :=
      (hv.comp (measurable_const.prodMk measurable_id)).eNorm
    rw [lintegral_add_right _ hm']
    exact add_le_add (hU n x) (hV x)
  have hw := tendsto_lintegral_of_dominated_convergence (μ:=volume) (F:=r) (f:=fun _ => 0)
    (fun x => 2 * (‖φ x‖ₑ * g (t,x)))
    (fun n => (hm n).eNorm.lintegral_prod_right') (fun n => ae_of_all _ (hB n))
    (by rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf) (ae_of_all _ hlim)
  rw [lintegral_zero] at hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun _ => zero_le) ?_
  intro n
  have h₁ := tested_product_integrable (P:=P) (hu n) hφ hf ENNReal.one_ne_top
    (fun x => by simpa using hU n x)
  have h₂ := tested_product_integrable (P:=P) hv hφ hf ENNReal.one_ne_top
    (fun x => by simpa using hV x)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm
    (((test_meas hφ (hu n)).sub (test_meas hφ hv)).aestronglyMeasurable)]
  unfold r
  rw [lintegral_lintegral_swap (f:=fun x ω => ‖f n x ω‖ₑ) (hm n).eNorm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae] with ω i₁ i₂
  have h := eNorm_integral_le_lintegral_eNorm (μ:=volume) (fun x => f n x ω)
  simp only [uncurry] at i₁ i₂
  simp only [f,mul_sub,integral_sub i₁ i₂] at h
  simpa only [Pi.sub_apply,test,f,mul_sub] using h

theorem upperStep_first (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : IsHarmonic heat volume s g) (ha : 1 < α) (hβ : 0 ≤ β)
    (hq : s ≤ q.1) (k : ℕ) :
    (∫⁻ ω, ‖upperStep N α β s g q k ω‖ₑ ∂P) ≤ g q := by
  rw [← upper_mean hN hg ha hβ (invLevel_pos k) hq]
  apply lintegral_mono
  intro ω
  simp only [upperStep,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

def testStep (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β t : ℝ)
    (g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞) (φ : (Fin 2 → ℝ) → ℝ) (k : ℕ) :=
  test φ (fun x => upperStep N α β 0 g (t,x) k)

def testFull (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β t : ℝ)
    (g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞) (φ : (Fin 2 → ℝ) → ℝ) :=
  test φ (fun x => full N α β 0 g (t,x))

lemma upperStep_spatial_meas (hg : Measurable g) (k : ℕ) :
    Measurable (uncurry fun x => upperStep N α β 0 g (t,x) k) :=
  ((measurable_sol_kernel heat _ 0 g measurable_heat (measurable_weightTop β (invLevel k))
    hg (massTop α β (invLevel k)) N).comp
      (((measurable_const (a:=t)).prodMk measurable_fst).prodMk measurable_snd)).ennreal_toReal

lemma full_slice (hg : Measurable g) :
    Measurable (uncurry fun x => full N α β 0 g (t,x)) := by
  let r := fun u : (Fin 2 → ℝ) × Ω => ((t,u.1),u.2)
  have hr : Measurable r := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  change Measurable (uncurry (full N α β 0 g) ∘ r)
  exact (measurable_full hg).comp hr

lemma testFull_meas (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (testFull N α β t g φ) :=
  test_meas (V:=fun x => full N α β 0 g (t,x)) hφ (full_slice hg)

theorem testStep_limit (hN : SatisfiesMecke N P (intensity 2 α))
    (m : Profile) (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) (hφ : Measurable φ) (hf : testMass m.val t φ ≠ ∞) :
    Tendsto (fun k => eLpNorm (testStep N α β t m.val φ k - testFull N α β t m.val φ) 1 P)
      atTop (𝓝 0) := by
  refine test_limit (U:=fun k x => upperStep N α β 0 m.val (t,x) k)
    (V:=fun x => full N α β 0 m.val (t,x)) hφ hf
    (upperStep_spatial_meas (N:=N) (α:=α) (β:=β) (t:=t) m.heatFlow.measurable) ?_ ?_ ?_ ?_
  · exact full_slice m.heatFlow.measurable
  · exact fun k x => upperStep_first hN m.heatFlow ha hβ (q:=(t,x)) ht k
  · exact fun x => (m.full_enorm (q:=(t,x)) hN ha ha' hβ ht).le
  · exact fun x => m.full_l1 (q:=(t,x)) hN ha ha' hβ ht

end NonlinearEW.Ordered
