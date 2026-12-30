import NonlinearEW.BiasTransfer
import NonlinearEW.SharpSecondDenseLimit

/-! The exact weak-coupling order for a fixed spatial test of positive integral. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


lemma transfer {D : Flat.Probe} {α β M L : ℝ} (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (hM : 2 ≤ M) (hL : 0 < L)
    (h : escapeCost D / (α-1)*M^(1-α) ≤ L/2) :
    L/2 * (2-α+g α (strength α β)) ≤
      L * (2-α+g α (strength α β)) - escape D α β (M*Stein.cutoff α) := by
  rw [escape_eq D hα h₂ hβ (by linarith),
    show escapeCost D * ((2-α)/(α-1)*M^(1-α)) =
      escapeCost D / (α-1)*M^(1-α)*(2-α) by ring]
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h₂.le),
    mul_pos hL (g_pos h₂ (strength_pos hα hβ))]

variable (D : Flat.Probe)
/-- The two constants depend only on the time and spatial test, uniformly over
sequences of couplings, probability spaces and Poisson measures. -/
theorem uniform_rate (hh : 0 < ∫ x, D.h x) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
      {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
      {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)],
      (∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n))) →
      (∀ n, 1 < α n) → (∀ n, α n < 2) → (∀ n, 0 < β n) →
      Tendsto α atTop (𝓝 2) →
      Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0) →
      ∀ᶠ n in atTop,
      let rate := 2-α n + g (α n) (strength (α n) (β n))
      let distance := wassersteinOne
        ((P n).map (Flat.mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance)
      ENNReal.ofReal (c*rate) ≤ distance ∧ distance ≤ ENNReal.ofReal (C*rate) := by
  obtain ⟨d,r,hd₀,hp⟩ := Thin.spot_exists D hh
  let c := (Thin.denseScale D d r ^ 2)⁻¹
  let R := Thin.denseScale D d r ^ 12
  have hc : 0 < c := by
    unfold c
    have := Thin.denseScale_pos D d r
    positivity
  have hv := variance_positive D hh
  obtain ⟨u,hu,hs,hr,he⟩ := choose_parameter D hv hc R
  let L := witness D c u
  have hL : 0 < L := witness_pos D hu hv hc
  obtain ⟨M,hM,hcut⟩ := choose_mark D hL
  let C := upperConst D + L
  have hC : L/2 < C := by unfold C; linarith [upperConst_pos D hv]
  refine ⟨L/2,C,half_pos hL,hC,?_⟩
  intro α β Ω _ P _ N _ hN ha hb hβ h hg
  have hd := Thin.eventual_fixed D hN ha hb hβ h hg hd₀ hp
  have hup := eventual_upper D hN ha hb hβ h hg hv
  have hf := scale_limit hb h hg
  have hmf := hf.const_mul M
  rw [mul_zero] at hmf
  filter_upwards [hup, hd, mark_limit D h hM hcut, hf.eventually_lt_const zero_lt_one,
    hmf.eventually_lt_const zero_lt_one] with n hn₀ hn ht hx hy
  have h₁ := full_lower D (hN n) (ha n) (hb n) (hβ n) hM ht.1 hu hs hr hv hc he hx.le
    (fun htg => hn htg M (by linarith) ht.1 hy.le)
  dsimp only
  rw [Flat.tested_mild_law D (hN n) (ha n) (hβ n).le]
  refine ⟨?_,hn₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hL.le) (add_nonneg (sub_nonneg.mpr (hb n).le)
      (g_pos (hb n) (strength_pos (ha n) (hβ n))).le)))⟩
  exact witness_lower D (hN n) (ha n) (hb n) (hβ n) hu hs hv
    ((transfer (ha n) (hb n) (hβ n) hM hL ht.2).trans h₁)

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))

include hN ha hb hβ h hg

/-- The sharp Wasserstein rate for the full, flat, predictable mild solution. -/
theorem sharp_mild (hh : 0 < ∫ x, D.h x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      let rate := 2-α n + g (α n) (strength (α n) (β n))
      let distance := wassersteinOne
        ((P n).map (Flat.mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance)
      ENNReal.ofReal (c*rate) ≤ distance ∧ distance ≤ ENNReal.ofReal (C*rate) := by
  obtain ⟨c,C,hc,hC,he⟩ := uniform_rate D hh
  exact ⟨c,C,hc,hc.trans hC,he hN ha hb hβ h hg⟩

end NonlinearEW.Sharp.Bias
