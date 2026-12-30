import NonlinearEW.SobolevDistribution

/-!
# Every smooth compact localization is a continuous H⁻ʳ-valued coordinate
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

open scoped Distributions
open TopologicalSpace
variable {s : ℝ}

def multiplied (φ : Cutoff E) (ψ : 𝓢(E,ℂ)) : CompactTest E where
  val := φ.times ψ
  compact := by
    rw [show ⇑(φ.times ψ) = φ.val • ⇑ψ from funext fun x => Cutoff.times_apply _ _ _]
    exact φ.compact.smul_right

def productTest (φ : Cutoff E) (ψ : 𝓢(E,ℂ)) := smoothTest (multiplied φ ψ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma productTest_apply (φ : Cutoff E) (ψ : 𝓢(E,ℂ)) (x : E) :
    productTest φ ψ x = φ.val x • ψ x := Cutoff.times_apply _ _ _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma support_multiplied (φ : Cutoff E) (ψ : 𝓢(E,ℂ)) :
    tsupport (multiplied φ ψ).val ⊆ tsupport φ.val := by
  apply closure_mono
  intro x hx
  exact fun h => hx (by change φ.times ψ x = 0; rw [Cutoff.times_apply,h,zero_smul])

def level (φ : Cutoff E) :=
  (eventually_atTop.mp (window_exhausts φ.compact)).choose

def localize (hr : 0 ≤ r) (φ : Cutoff E) (v : Local E (-r)) :=
  op hr φ (v.val (level φ))

lemma continuous_localize (hr : 0 ≤ r) (φ : Cutoff E) : Continuous (localize hr φ) :=
  (op hr φ).continuous.comp ((continuous_apply _).comp continuous_subtype_val)

lemma distribution_eq (v : Local E s) (φ : Cutoff E) (ψ : 𝓢(E,ℂ)) {n : ℕ}
    (hn : ∀ m ≥ n, ∀ x ∈ tsupport φ.val, (window E m).val x = 1) :
    distribution v (productTest φ ψ) = test s (φ.times ψ) (v.val n) := by
  rw [productTest,distribution_compact]
  exact pairing_at _ _ (n:=n) fun m hm x hx => hn m hm x (support_multiplied _ _ hx)

lemma localize_test (hr : 0 ≤ r) (φ : Cutoff E) (v : Local E (-r)) (ψ : 𝓢(E,ℂ)) :
    test (-r) ψ (localize hr φ v) = distribution v (productTest φ ψ) := by
  rw [localize,test_apply,op_toDistr,Cutoff.multiply_apply]
  exact (distribution_eq v φ ψ (eventually_atTop.mp (window_exhausts φ.compact)).choose_spec).symm

lemma distribution_window (v : Local E s) (j : ℕ) (ψ : 𝓢(E,ℂ)) :
    distribution v (productTest (window E j) ψ) = test s ψ (v.val j) := by
  rw [(localSet_iff _).mp v.property j ψ]
  apply distribution_eq
  intro m hm x hx
  apply window_one
  change x ∈ tsupport (bump E j) at hx
  rw [ContDiffBump.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at hx
  change ‖x‖ ≤ (j:ℝ)+2 at hx
  have h₁ : (j:ℝ)+1 ≤ m := by exact_mod_cast hm
  linarith

lemma localize_window (hr : 0 ≤ r) (v : Local E (-r)) (j : ℕ) :
    localize hr (window E j) v = v.val j := by
  apply BesselPotentialSpace.ext
  ext ψ
  exact (localize_test hr _ v ψ).trans (distribution_window v j ψ)

lemma distribution_injective (s : ℝ) : Injective (distribution (E:=E) (s:=s)) := by
  intro v w h
  refine Subtype.ext (funext fun j => BesselPotentialSpace.ext ?_)
  ext ψ
  rw [←test_apply,←test_apply,←distribution_window,←distribution_window,h]

theorem tendsto_iff (hr : 0 ≤ r) {A : Type*} {l : Filter A}
    {x : A → Local E (-r)} {v : Local E (-r)} :
    Tendsto x l (𝓝 v) ↔ ∀ φ, Tendsto (localize hr φ ∘ x) l (𝓝 (localize hr φ v)) := by
  refine ⟨fun ht φ => ((continuous_localize hr φ).tendsto _).comp ht,fun h => ?_⟩
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [Function.comp_def,localize_window] using h (window E j)

end Multiplier
end NonlinearEW.Sobolev
