import NonlinearEW.OrderedExpansion

/-!
# Absolutely convergent ordered chaoses

The deterministic first-moment criterion gives almost-sure convergence,
an integrable measurable representative on configurations and a testing
formula against all bounded configuration observables.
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

def chaos (μ : Measure (Atom X)) [SigmaFinite μ] (t : ℝ) (K : ℕ → Path X → ℝ) (m : Env X) :=
  ∑' n, I μ n t (K n) m

structure FirstSeries (μ : Measure (Atom X)) (t : ℝ) (K : ℕ → Path X → ℝ) : Prop where
  meas : ∀ n, Measurable (K n)
  finite : (∑' n, 2^n * ∫⁻ p, ‖K n p‖ₑ ∂simplex μ n t) ≠ ∞

omit [SigmaFinite μ] in
lemma FirstSeries.kernel_integrable (h : FirstSeries μ t K) (n : ℕ) :
    Integrable (K n) (simplex μ n t) := by
  refine ⟨(h.meas n).aestronglyMeasurable,lt_of_le_of_lt ?_ h.finite.lt_top⟩
  refine le_trans ?_ (le_tsum _ n)
  exact le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num))

theorem measurable_chaos (hm : ∀ n, Measurable (K n)) :
    Measurable (chaos μ t K) :=
  Measurable.tsum (fun n => measurable_I (μ:=μ) (t:=t) (k:=n) (hm n))

theorem measurable_chaos_param {A : Type*} [MeasurableSpace A] {u : A → ℝ}
    {f : A → ℕ → Path X → ℝ} {m : A → Env X}
    (hu : Measurable u) (hf : ∀ n, Measurable (uncurry (fun a => f a n))) (hm : Measurable m) :
    Measurable (fun a => chaos μ (u a) (f a) (m a)) :=
  Measurable.tsum (fun n => measurable_I_param (μ:=μ) n hu (hf n) hm)

theorem FirstSeries.first (h : FirstSeries μ t K) (hN : SatisfiesMecke N P μ) :
    (∑' n, ∫⁻ ω, ‖I μ n t (K n) (N ω)‖ₑ ∂P) ≤ ∑' n, 2^n * ∫⁻ p, ‖K n p‖ₑ ∂simplex μ n t :=
  tsum_le_tsum (fun n => I_first hN n t (h.meas n))

theorem FirstSeries.hasSum_ae (h : FirstSeries μ t K) (hN : SatisfiesMecke N P μ) :
    ∀ᵐ ω ∂P, HasSum (fun n => I μ n t (K n) (N ω)) (chaos μ t K (N ω)) := by
  have hm (n) : Measurable (fun ω => I μ n t (K n) (N ω)) :=
    (measurable_I (h.meas n)).comp N.measurable
  filter_upwards [summable_ae hm (ne_top_of_le_ne_top h.finite (h.first hN))] with ω hw
  exact hw.of_norm.hasSum

lemma lintegral_tsum_enorm {A : Type*} [MeasurableSpace A] {ν : Measure A} {f : ℕ → A → ℝ}
    (hm : ∀ n, Measurable (f n)) :
    (∫⁻ a, ‖∑' n, f n a‖ₑ ∂ν) ≤ ∑' n, ∫⁻ a, ‖f n a‖ₑ ∂ν := by
  rw [← lintegral_tsum (f:=fun n a => ‖f n a‖ₑ) (fun n => (hm n).eNorm.aemeasurable)]
  exact lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm

theorem FirstSeries.chaos_first (h : FirstSeries μ t K) (hN : SatisfiesMecke N P μ) :
    (∫⁻ ω, ‖chaos μ t K (N ω)‖ₑ ∂P) ≤ ∑' n, 2^n * ∫⁻ p, ‖K n p‖ₑ ∂simplex μ n t :=
  (lintegral_tsum_enorm (f:=fun n ω => I μ n t (K n) (N ω))
    (fun n => (measurable_I (h.meas n)).comp N.measurable)).trans (h.first hN)

theorem FirstSeries.integrable (h : FirstSeries μ t K) (hN : SatisfiesMecke N P μ) :
    Integrable (fun ω => chaos μ t K (N ω)) P :=
  ⟨((measurable_chaos h.meas).comp N.measurable).aestronglyMeasurable,
    (h.chaos_first hN).trans_lt h.finite.lt_top⟩

theorem FirstSeries.duality (h : FirstSeries μ t K) (hN : SatisfiesMecke N P μ)
    (hH : Measurable H) (hb : ∀ m, |H m| ≤ B) :
    (∫ ω, chaos μ t K (N ω) * H (N ω) ∂P) =
    ∑' j, ∫ p, K j p * expectedD N P H (Finset.range j) p ∂simplex μ j t := by
  let f := fun n ω => I μ n t (K n) (N ω)
  have hm (n) : AEStronglyMeasurable (fun ω => f n ω * H (N ω)) P :=
    (((measurable_I (h.meas n)).comp N.measurable).mul
      (hH.comp N.measurable)).aestronglyMeasurable
  have hi := summable_mul_bound (f:=f) (Y:=fun ω => H (N ω))
    (ne_top_of_le_ne_top h.finite (h.first hN)) (fun _ => hb _)
  refine Eq.trans (integral_congr_ae ?_) ((integral_tsum hm hi).trans ?_)
  · exact ae_of_all _ fun _ => tsum_mul_right.symm
  · exact tsum_congr fun j => Ordered.duality hN (h.meas j) (h.kernel_integrable j) hH hb

end NonlinearEW.Ordered
