import NonlinearEW.OrderedDistance

/-!
# Approximation by expanding restrictions of the ordered domain

Each cutoff either retains a row or sets its kernel to zero. Increasing
domains are not required. Eventual agreement at each deterministic row
and a finite limiting energy give L² convergence.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {K : ℕ → Path X → ℝ} {H : Env X → ℝ} {B : ℝ}
variable {J : ℕ → Path X → ℝ} {ι : Type*} {u : Filter ι} [u.IsCountablyGenerated]
  {A : ι → ℕ → Path X → ℝ}

def Retains (K J : ℕ → Path X → ℝ) : Prop :=
  K 0 0 = J 0 0 ∧ ∀ n p, J (n+1) p = K (n+1) p ∨ J (n+1) p = 0

namespace Retains

omit [MeasurableSpace X] in
lemma sub_le (h : Retains K J) (n : ℕ) (p : Path X) :
    ‖(J-K) (n+1) p‖ₑ ^ 2 ≤ ‖K (n+1) p‖ₑ ^ 2 := by
  rcases h.2 n p with he | he <;> simp [he]

omit [SigmaFinite μ] in
lemma second (h : Retains K J) (h₂ : SecondSeries μ t K) (hm : ∀ n, Measurable (J n)) :
    SecondSeries μ t J := by
  refine h₂.mono hm ?_
  intro n p
  rcases h.2 n p with he | he <;> simp [he]

omit [SigmaFinite μ] in
lemma error_le (h : Retains K J) (μ : Measure (Atom X)) (t : ℝ) (n : ℕ) :
    squareMass μ t (J-K) n ≤ squareMass μ t K n :=
  lintegral_mono (h.sub_le _)

end Retains

namespace SecondSeries

omit [SigmaFinite μ] in
lemma term_tendsto (h : SecondSeries μ t K)
    (hm : ∀ᶠ i in u, ∀ n, Measurable (A i n)) (hd : ∀ᶠ i in u, Retains K (A i))
    (he : ∀ n p, ∀ᶠ i in u, A i n p = K n p) (n : ℕ) :
    Tendsto (fun i => squareMass μ t (A i-K) n) u (𝓝 0) := by
  let F := fun i p => ‖(A i-K) (n+1) p‖ₑ ^ 2
  have hlim : Tendsto (fun i => ∫⁻ p, F i p ∂simplex μ (n+1) t) u
      (𝓝 (∫⁻ _p, (0:ℝ≥0∞) ∂simplex μ (n+1) t)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun p => ‖K (n+1) p‖ₑ ^ 2)
      ?_ ?_ (h.term_finite _) ?_
    · exact hm.mono fun _ hi => ((hi _).sub (h.meas _)).eNorm.pow_const _
    · exact hd.mono fun _ hi => ae_of_all _ (hi.sub_le n)
    · filter_upwards with p
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he (n+1) p] with i hi
      simp only [F,Pi.sub_apply,hi,sub_self,eNorm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [lintegral_zero] at hlim
  exact hlim

omit [SigmaFinite μ] in
theorem error_tendsto (h : SecondSeries μ t K)
    (hm : ∀ᶠ i in u, ∀ n, Measurable (A i n)) (hd : ∀ᶠ i in u, Retains K (A i))
    (he : ∀ n p, ∀ᶠ i in u, A i n p = K n p) :
    Tendsto (fun i => ∑' n, squareMass μ t (A i-K) n) u (𝓝 0) := by
  have hfin : (∫⁻ n, squareMass μ t K n ∂Measure.count) ≠ ∞ := by
    rw [MeasureTheory.lintegral_count]
    exact h.finite
  have hlim : Tendsto (fun i => ∫⁻ n, squareMass μ t (A i-K) n ∂Measure.count) u
      (𝓝 (∫⁻ _n : ℕ, (0:ℝ≥0∞) ∂Measure.count)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (squareMass μ t K)
      (Eventually.of_forall fun _ => measurable_of_countable _) ?_ hfin ?_
    · exact hd.mono fun _ hi => ae_of_all _ (hi.error_le μ t)
    · exact ae_of_all _ (h.term_tendsto hm hd he)
  simp only [lintegral_zero,MeasureTheory.lintegral_count] at hlim
  exact hlim

theorem chaos_tendsto (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ)
    (h₁ : ∀ᶠ i in u, FirstSeries μ t (A i)) (hd : ∀ᶠ i in u, Retains K (A i))
    (he : ∀ n p, ∀ᶠ i in u, A i n p = K n p) :
    Tendsto (fun i => eLpNorm ((fun ω => chaos μ t (A i) (N ω)) - h.value hN) 2 P) u (𝓝 0) := by
  have hlim := h.error_tendsto (h₁.mono fun _ hh => hh.meas) hd he
  have hpow := (ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hpow
  refine hpow.congr' ?_
  filter_upwards [h₁,hd] with i hi hr
  have h₂ := hr.second h hi.meas
  dsimp only [Function.comp_apply]
  rw [← h₂.norm_distance h hN hr.1.symm]
  exact eLpNorm_congr_ae ((h₂.value_ae hN hi).sub (EventuallyEq.rfl))

end SecondSeries
end NonlinearEW.Ordered
