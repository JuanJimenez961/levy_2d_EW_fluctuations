import NonlinearEW.StrongSpaceGaussian
import NonlinearEW.StrongSpaceDensity

/-!
# Almost-sure failure of local square integrability for the limiting field
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
variable [Countable ι] [Countable κ] {g₀ : ℝ} {ht : ∀ i, 0 < T i}
  {μ : Measure (State ι κ r)} [IsFiniteMeasure μ]
  (hμ : LimitLaw g₀ ht D μ) (hg₀ : g₀ ∈ Ico 0 Positive.critical)
  {φ : Cutoff Space2}

include hμ hg₀

lemma LimitLaw.null_bound (i : ι) (hφ : ∃ x, φ.val x ≠ 0) (M : ℝ) :
    μ {v | ∀ ψ, |localPair φ (v.1 i) ψ| ≤ M * ‖embed ψ‖} = 0 := by
  by_contra hA
  let A : Set (State ι κ r) := {v | ∀ ψ, |localPair φ (v.1 i) ψ| ≤ M * ‖embed ψ‖}
  let Z (v : State ι κ r) := localPair φ (v.1 i)
  have hm (ψ) : Measurable fun v => Z v ψ :=
    ((continuous_localPair _ _ _).comp ((continuous_apply i).comp continuous_fst)).measurable
  obtain ⟨C,hC,hf,hz⟩ := hμ.restricted hg₀ hA
  have h (ψ) : C * (∫⁻ q, ‖⟪embed ψ,energy φ (T i) q⟫‖ₑ ^ 2) ≤
      ∫⁻ v in A, ‖Z v ψ‖ₑ ^ 2 ∂μ := by
    simp_rw [energy_inner (ht i)]
    exact hz (.inl (i,localizedBy φ ψ))
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact finite_trace hm (energy_inner_meas (ht i) φ) hf h (M:=M) (fun _ hv => hv)
    dense_embed hC (energy_infinite (ht i) hφ)

/-- Every prescribed nonzero cutoff gives a distribution which
almost surely has no global square-integrable representative. -/
theorem LimitLaw.no_density (i : ι) (hφ : ∃ x, φ.val x ≠ 0) :
    ∀ᵐ v ∂μ, ¬ HasDensity φ (v.1 i) := by
  have h (m : ℕ) : ∀ᵐ v ∂μ, ¬ (∀ ψ, |localPair φ (v.1 i) ψ| ≤ (m:ℝ) * ‖embed ψ‖) := by
    rw [ae_iff]
    simpa only [not_not] using hμ.null_bound hg₀ i hφ m
  filter_upwards [ae_all_iff.mpr h] with v hv
  rintro hd
  obtain ⟨m,hm⟩ := hd.bounded
  exact hv m hm

/-- The endpoint fails at every one of the chosen positive times
on a single probability-one event. -/
theorem LimitLaw.not_localL2 :
    ∀ᵐ v ∂μ, ∀ i, ¬ LocalL2 (v.1 i) := by
  have hφ : ∃ x, (window Space2 0).val x ≠ 0 :=
    ⟨0,(window_one 0 (by simp)).trans_ne one_ne_zero⟩
  filter_upwards [ae_all_iff.mpr fun i => hμ.no_density hg₀ i hφ] with v hv
  exact fun i hi => hv i (hi.density _)

end NonlinearEW.StrongSpace
