import NonlinearEW.OrderedStochasticRate

/-!
# Uniform one-point Wasserstein estimate

This is the quantitative flat-field lemma of the companion manuscript.
The estimate is uniform in the noise and the strength over the full
polynomial range. It applies to the predictable mild solution.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (A C U critical radius variance density ell smallScale minimumCap
  subcritical Schedule Mesh Ready Region)
variable {G D c t s b τ α β κ M : ℝ} {i j m J : ℕ}
open NonlinearEW.Positive (area costFactor)
open NonlinearEW.Positive.Normal (v v_nn Centered normalConstant normalConstant_pos)
open IndependentArray (logLaw)
variable {p : Plan G D c}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]

open NonlinearEW.White (Profile strength)
open NonlinearEW.Thinning (lognormal)

def flatRate (κ τ : ℝ) := √(κ * τ * (1 + log (1/τ)))

lemma scale_le_flatRate (hk : 0 < κ) (hτ : 0 < τ) :
    √(costScale κ τ) ≤ flatRate κ τ := by
  rw [costScale,smallScale,ell,flatRate,one_div,log_inv,← mul_assoc]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (mul_pos hk hτ).le)

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))
include r hN

theorem measurable_field_rate :
    wassersteinOne (P.map (Profile.flat.full N α β (1,0)))
      ((gaussianReal 0 1).map (lognormal κ)) ≤
      ENNReal.ofReal (p.bound * flatRate κ (2-α)) := by
  have hl := (r.field hN).mono (mul_le_mul_of_nonneg_left
    (scale_le_flatRate r.strength r.pos) p.bound_pos.le)
  exact hl.wasserstein (Profile.flat.full_at _) (logLaw_meas (potential κ))
    (Profile.flat.full_int hN r.alpha r.beta.le zero_le_one)
    ((logLaw_second (potential_pos r.inside).le).1.integrable (by norm_num))

theorem predictable_rate :
    wassersteinOne (P.map (fun ω => predictableSolution α β N (1,ω) 0))
      ((gaussianReal 0 1).map (lognormal κ)) ≤
      ENNReal.ofReal (p.bound * flatRate κ (2-α)) := by
  rw [← Measure.map_congr ((Flat.flat_mild hN r.alpha r.alpha_upper r.beta.le).2 1 0).1]
  exact r.measurable_field_rate hN

end Run

/-- Uniformly for c τ^D ≤ κ ≤ G, the Wasserstein distance to H_κ
is bounded by a constant times √(κ τ (1 + log(1/τ))). -/
theorem strongflat (hG : G < critical) (hc : 0 < c) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ in 𝓝[>] (0:ℝ),
      ∀ α β κ : ℝ, 2-α = τ → 0 < β → c*τ^D ≤ κ → κ ≤ G → α*β^α = κ*τ^2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω Profile.Z} [IsSFiniteKernel N],
        SatisfiesMecke N P (intensity 2 α) →
        wassersteinOne (P.map (fun ω => predictableSolution α β N (1,ω) 0))
          ((gaussianReal 0 1).map (lognormal κ)) ≤
          ENNReal.ofReal (B * flatRate κ τ) := by
  rcases lt_or_ge 0 G with hp|hp
  · obtain ⟨p⟩ := Plan.exists_plan ⟨hp,hG⟩ hD hc
    refine ⟨p.bound,p.bound_pos,?_⟩
    filter_upwards [p.small_eventually] with τ hτ
    intro α β κ he hβ hl hu hk Ω _ P _ N _ hN
    subst τ
    exact Run.predictable_rate (p:=p) ⟨hτ,hβ,hl,hu,hk⟩ hN
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  intro α β κ he hβ hl hu hk
  exact False.elim ((not_lt.mpr hp) ((mul_pos hc (Real.rpow_pos_of_pos hτ D)).trans_le
    (hl.trans hu)))

/-- Sequence formulation using the coupling parameter from the main paper. -/
theorem strongflat_sequence {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hG : G < critical) (hc : 0 < c) (hD : 0 < D)
    (hl : ∀ᶠ n in atTop, c*(2-α n)^D ≤ g (α n) (strength (α n) (β n)))
    (hu : ∀ᶠ n in atTop, g (α n) (strength (α n) (β n)) ≤ G) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      wassersteinOne ((P n).map (fun ω => predictableSolution (α n) (β n) (N n) (1,ω) 0))
        ((gaussianReal 0 1).map (lognormal (g (α n) (strength (α n) (β n))))) ≤
        ENNReal.ofReal (B * flatRate (g (α n) (strength (α n) (β n))) (2-α n)) := by
  obtain ⟨B,hB,h⟩ := strongflat hG hc hD
  refine ⟨B,hB,?_⟩
  have hx : Tendsto (fun n => 2-α n) atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using ht.const_sub 2,Eventually.of_forall fun n => sub_pos.mpr (hα n)⟩
  filter_upwards [hx.eventually h,hl,hu] with n hn hl' hu'
  refine hn _ _ _ rfl (hβ n) hl' hu' ?_ (hN n)
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 (sub_pos.mpr (hα n)).ne')).symm

end Rate
end NonlinearEW.Ordered
