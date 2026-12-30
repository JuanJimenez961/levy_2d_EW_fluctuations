import NonlinearEW.CoupledSpace
import NonlinearEW.ConfigComplete
import NonlinearEW.HilbertDriven

/-!
# Hilbert integrals for the two independent canonical Gaussian components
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

/-- Existence on the fixed canonical Gaussian space, for each
deterministic positive-time Hilbert input. -/
theorem white_integral {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {F : Input d H} (hF : F.Future) :
    ∃ U : Canonical.Ω d → H, IsWhiteIntegral F (Canonical.W d) U := by
  have h₂ : (2:ℝ) ∈ closure (Ioo 1 2) := by rw [closure_Ioo (by norm_num)]; norm_num
  obtain ⟨α,hα,h⟩ := mem_closure_iff_seq_limit.mp h₂
  obtain ⟨_,U,_,hU,_⟩ := driven (fun n => Configuration.mecke (intensity d (α n)))
    (fun n => (hα n).1) (fun n => (hα n).2) h F hF (Canonical.W d)
  exact ⟨U,hU⟩

lemma heat_future {t : ℝ} (hr : 0 < r) (ht : 0 < t) (φ : Cutoff Space2) :
    (heatInput hr φ ht).Future := by
  intro z hz
  apply eq_of_realTest
  intro ψ
  rw [eval_heat,map_zero,ite_eq_right (fun h => (not_lt.mpr hz) h.1)]

lemma heat_product {t : ℝ} (hr : 0 < r) (ht : 0 < t) (φ : Cutoff Space2)
    (ψ : 𝓢(Space2,ℂ)) :
    (heatInput hr φ ht).project (realTest (-r) ψ) =
      ((compact (productTest φ ψ)).probe ht).data.o.asTest := by
  apply test_ext
  intro z
  rw [Input.project_val,eval_heat,Flat.Probe.kernel]
  rfl

variable {g₀ : ℝ} {ht : ∀ i, 0 < T i} {Y : Ω → JointState ι κ q r}
  (hm : Measurable Y) (hY : ∀ c, jointRead c ∘ Y =ᵐ[probability] mixed g₀ ht D c)

include hm hY

/-- Every localization of the noise acts on the first copy alone. -/
theorem noise_cutoff (hq : 3/2 < q) (φ : Cutoff Space3) :
    ∃ U : Canonical.Ω 2 → H^{-q}(Space3), IsWhiteIntegral (noiseInput hq φ) (Canonical.W 2) U ∧
      (fun ω => (Y ω).1.sectionAt φ) =ᵐ[probability] (fun ω => U ω.1) := by
  obtain ⟨U,hU⟩ := white_integral (noise_future hq φ)
  have hc : Continuous (fun z : JointState ι κ q r => z.1.sectionAt φ) :=
    (LocalDistribution.continuous_sectionAt φ).comp continuous_fst
  refine ⟨U,hU,ae_eq_of_realTest (hc.measurable.comp hm) (hU.meas.comp measurable_fst) ?_⟩
  intro ψ
  have hp := hU.project (realTest (-q) ψ)
  rw [noise_product] at hp
  have hp' : (fun ω : Ω => realTest (-q) ψ (U ω.1)) =ᵐ[probability]
      W (noiseTest (compact (productTest φ ψ))) := Measure.quasiMeasurePreserving_fst.ae hp
  filter_upwards [hY (.inl (compact (productTest φ ψ))),hp'] with ω he hv
  change (test (-q) ψ ((Y ω).1.sectionAt φ)).re = _
  rw [LocalDistribution.evaluate,hv]
  exact he

/-- Each localized output is the sum of two Hilbert white integrals.
Exactly the same deterministic heat integrand is used on the two copies. -/
theorem output_cutoff (hr : 0 < r) (i : ι) (φ : Cutoff Space2) :
    ∃ U : Canonical.Ω 2 → H^{-r}(Space2), IsWhiteIntegral (heatInput hr φ (ht i)) (Canonical.W 2) U ∧
      (fun ω => ((Y ω).2.1 i).sectionAt φ) =ᵐ[probability]
        (fun ω => U ω.1 + Real.sqrt (Positive.variance g₀ - 1) • U ω.2) := by
  obtain ⟨U,hU⟩ := white_integral (heat_future hr (ht i) φ)
  have hc : Continuous (fun z : JointState ι κ q r => (z.2.1 i).sectionAt φ) :=
    (LocalDistribution.continuous_sectionAt φ).comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  refine ⟨U,hU,ae_eq_of_realTest (hc.measurable.comp hm)
    ((hU.meas.comp measurable_fst).add ((hU.meas.comp measurable_snd).const_smul _)) ?_⟩
  intro ψ
  have hp := hU.project (realTest (-r) ψ)
  rw [heat_product] at hp
  let B := (compact (productTest φ ψ)).probe (ht i)
  have h₁ : (fun ω : Ω => realTest (-r) ψ (U ω.1)) =ᵐ[probability]
      W B.data.o.asTest := Measure.quasiMeasurePreserving_fst.ae hp
  have h₂ : (fun ω : Ω => realTest (-r) ψ (U ω.2)) =ᵐ[probability]
      W' B.data.o.asTest := Measure.quasiMeasurePreserving_snd.ae hp
  filter_upwards [hY (.inr (.inl (i,compact (productTest φ ψ)))),h₁,h₂] with ω he ha hb
  rw [map_add,map_smul,smul_eq_mul,ha,hb]
  change (test (-r) ψ (((Y ω).2.1 i).sectionAt φ)).re = _
  rw [LocalDistribution.evaluate]
  exact he

end NonlinearEW.Coupled
