import NonlinearEW.FlatCase
import NonlinearEW.CoupledVector
import NonlinearEW.CoupledSpaceReal

/-!
# Joint convergence of the noise and the predictable flat solution

The heat response to the first limiting noise has coefficient one at every
subcritical coupling. The remaining variance is carried by a second,
independent white noise. All spaces and all random variables are constructed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.FlatCase
open NonlinearEW.White NonlinearEW.StrongSpace NonlinearEW.Sobolev
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions

variable {α β : ℕ → ℝ}
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) {g : ℝ} (hg : g ∈ Ico 0 Positive.critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 g))

theorem extra_noise_pos (hp : g ∈ Ioo 0 Positive.critical) :
    0 < Real.sqrt (Positive.variance g - 1) := by
  have hu := Positive.strictMonoOn_variance (show (0:ℝ) ∈ Ico 0 Positive.critical from
    ⟨le_rfl,hp.1.trans hp.2⟩) ⟨hp.1.le,hp.2⟩ hp.1
  rw [Positive.variance_zero] at hu
  exact Real.sqrt_pos.mpr (sub_pos.mpr hu)

include ha hb hβ h hg hl

/-- Every input coordinate is the normalized stable integral against the
very same noise that appears in the mild equation. -/
theorem joint_tested {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G : ι → Test 2) (hG : ∀ i, Transport.future (G i)) (D : κ → Flat.Probe) :
    ∃ X : ι → (n : ℕ) → Ω (α n) → ℝ,
      (∀ i n, (ξ (ha n) (hb n)).Extension
        (Transport.input (Ω (α n)) (α n) (G i)) (X i n)) ∧
      TendstoInDistribution
        (fun n => Joint.vector (Sum.elim (fun i => X i n)
          (fun j => observed (α n) (β n) (D j))))
        atTop (Joint.vector (Sum.elim (fun i => Coupled.W (G i))
          (fun j => Coupled.output g (D j)))) (fun n => P (α n)) Coupled.probability := by
  choose X hX using fun i n => Transport.input_pair (poisson (α n)) (ha n) (hb n) (hG i)
  refine ⟨X,fun i n => ?_,?_⟩
  · exact (Noise.extension_iff_integral
      (Transport.input_pred (poisson (α n)) (ha n) (hb n) (G i))).mpr (hX i n).2.1
  · refine (CoupledLaw.vector_all (fun n => poisson (α n)) ha hb hβ h hl hg G hG D X
      (fun i n => (hX i n).1)).congr ?_ EventuallyEq.rfl
    intro n
    filter_upwards [ae_all_iff.mpr (fun j => Flat.tested_mild_eq (D j)
      (poisson (α n)) (ha n) (hβ n).le)] with ω he
    ext i
    cases i with
    | inl i => rfl
    | inr j => exact he j

/-- The joint limit in the local Sobolev spaces for any countable
family of fixed positive times, together with additional scalar observations. -/
theorem joint_positive {ι κ : Type*} [Countable ι] [Countable κ]
    {T : ι → ℝ} {q r : ℝ} (hq : 3/2 < q) (hr : 0 < r)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ω (α n) → JointState ι κ q r) (Y : Coupled.Ω → JointState ι κ q r),
      (∀ n, JointSample (N (α n)) (P (α n)) (α n) (β n) hq ht D (X n)) ∧ Measurable Y ∧
      (∀ c, jointRead c ∘ Y =ᵐ[Coupled.probability] Coupled.mixed g ht D c) ∧
      (∀ᵐ ω ∂Coupled.probability, RealAction (Y ω).1.action ∧ PositiveSupport (Y ω).1.action ∧
        ∀ i, RealAction ((Y ω).2.1 i).action ∧ ¬ SquareLocal ((Y ω).2.1 i).action) ∧
      TendstoInDistribution X atTop Y (fun n => P (α n)) Coupled.probability := by
  have hf : Coupled.FiniteLimit α β (fun n => N (α n)) (fun n => P (α n)) g :=
    fun {_ _} _ _ _ _ G hG D X hX =>
      CoupledLaw.vector_all (fun n => poisson (α n)) ha hb hβ h hl hg G hG D X hX
  obtain ⟨X,Y,hX,hm,hY,h₂,hlim⟩ := Coupled.space_limit (fun n => poisson (α n))
    ha hb hβ h hg hl hf hq hr ht D
  refine ⟨X,Y,hX,hm,hY,?_,hlim⟩
  filter_upwards [Coupled.mixed_real hm hY hq hr,h₂] with ω hr' hs
  exact ⟨hr'.1,hr'.2.1,fun i => ⟨hr'.2.2 i,hs i⟩⟩

end NonlinearEW.FlatCase
