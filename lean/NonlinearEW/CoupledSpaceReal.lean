import NonlinearEW.CoupledSpaceCutoff

/-!
# Real distributions and positive-time support of the mixed limiting field
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Coupled

open NonlinearEW.StrongSpace
open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
variable {q : ℝ}
open NonlinearEW.Hilbert

lemma W_zero {B : Test 2} (h : ∀ z, B.val z = 0) : W B =ᵐ[probability] 0 :=
  Measure.quasiMeasurePreserving_fst.ae (white_zero (Canonical.W 2) h)

lemma W'_zero {B : Test 2} (h : ∀ z, B.val z = 0) : W' B =ᵐ[probability] 0 :=
  Measure.quasiMeasurePreserving_snd.ae (white_zero (Canonical.W 2) h)

lemma output_zero (g₀ : ℝ) {B : Flat.Probe} (h : ∀ z, B.data.o.asTest.val z = 0) :
    output g₀ B =ᵐ[probability] 0 := by
  filter_upwards [W_zero h,W'_zero h] with ω h₁ h₂
  rw [output,h₁,h₂,Pi.zero_apply,mul_zero,add_zero]

variable {g₀ : ℝ} {ht : ∀ i, 0 < T i} {Y : Ω → JointState ι κ q r}
  (hm : Measurable Y) (hY : ∀ c, jointRead c ∘ Y =ᵐ[probability] mixed g₀ ht D c)

include hm hY

lemma real_noise (hq : 3/2 < q) :
    ∀ᵐ ω ∂probability, RealAction (Y ω).1.action ∧ PositiveSupport (Y ω).1.action := by
  refine simultaneous_noise hq (Y:=Prod.fst ∘ Y) (continuous_fst.measurable.comp hm) ?_
  exact fun ψ hψ => (hY (.inl (compact ψ))).trans (W_zero (white_zero_test hψ))

lemma real_output [Countable ι] [Countable κ] (hr : 0 < r) :
    ∀ᵐ ω ∂probability, ∀ i, RealAction ((Y ω).2.1 i).action := by
  let := distribution_polish (ι:=ι) (κ:=κ) hr.le
  let A := {ψ : SmoothTests Space2 // ∀ x, (ψ x).re = 0}
  apply ae_all_iff.mpr
  intro i
  have hh (ψ : A) : ∀ᵐ ω ∂probability, evaluate (.inl (i,compact ψ.val)) (Y ω).2 = 0 :=
    (hY (.inr (.inl (i,compact ψ.val)))).trans (output_zero g₀ (zero_probe (ht i) ψ.property))
  have he := ae_all_closed (μ:=probability) (continuous_snd.measurable.comp hm)
    (Q:=fun ψ : A => fun x => evaluate (.inl (i,compact ψ.val)) x = 0)
    (fun _ => isClosed_eq (continuous_evaluate hr.le _) continuous_const) hh
  exact he.mono (fun _ hω => real_of_zero_re fun ψ hψ => hω ⟨ψ,hψ⟩)

/-- The distributional reality and positive-time support assertions
each hold on one common set of probability one, simultaneously for
all compact smooth test functions. -/
theorem mixed_real [Countable ι] [Countable κ] (hq : 3/2 < q) (hr : 0 < r) :
    ∀ᵐ ω ∂probability, RealAction (Y ω).1.action ∧ PositiveSupport (Y ω).1.action ∧
      ∀ i, RealAction ((Y ω).2.1 i).action := by
  filter_upwards [real_noise hm hY hq,real_output hm hY hr] with ω ha hb
  exact ⟨ha.1,ha.2,hb⟩

end NonlinearEW.Coupled
