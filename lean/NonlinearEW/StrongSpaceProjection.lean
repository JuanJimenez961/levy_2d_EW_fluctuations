import NonlinearEW.StrongSpaceProbe
import NonlinearEW.SobolevBand

/-!
# Variance domination for the localized ordered point approximation
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β b L κ G ρ t T M r e : ℝ}

open NonlinearEW.Ordered NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat masked maskedSpatial evolve
variable {v : ℝ} {φ : Cutoff Space2}

def observed (ht : 0 < t) (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) : Flat.Probe where
  t := t
  ht := ht
  h := spatialTest φ ψ
  measurable := spatialTest_meas φ ψ
  integrable := spatialTest_int φ ψ
  bound := SchwartzMap.seminorm ℂ 0 0 (φ.times ψ)
  bounded := spatialTest_bound φ ψ

def centered (N : Kernel Ω (Atom (Space 2))) (α β b L t : ℝ) (ω : Ω) (x : Space 2) :=
  process N α β b L t ω x - 1

lemma spatial_test_integrable {s : ℝ} {u : Space 2 → ℝ} {x : H^{s}(Space2)}
    (hv : Represents (spatial φ u) x) (ψ : 𝓢(Space2,ℂ)) :
    Integrable (fun y => spatialTest φ ψ y * u y) := by
  have hi := ((toPlane_volume.integrable_comp_emb toPlane.measurableEmbedding).mpr
    (integrable_pairing hv.int ψ)).re
  refine hi.congr (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply,spatial,spatialTest,Cutoff.times_apply,Complex.smul_re,smul_eq_mul,
    RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change (ψ (toPlane y)).re * (φ.val (toPlane y) * u y) = _
  ring

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma centered_test {X : Ω → H^{-r}(Space2)}
    (hX : Version P φ (centered N α β b L t) X) (ψ : 𝓢(Space2,ℂ)) :
    (fun ω => realTest (-r) ψ (X ω)) =ᵐ[P]
      fun ω => (∫ x, spatialTest φ ψ x * process N α β b L t ω x) - ∫ x, spatialTest φ ψ x := by
  filter_upwards [hX.rep] with ω hω
  rw [eval_spatial hω ψ]
  have hs := spatialTest_int φ ψ
  have he : (fun x => spatialTest φ ψ x * process N α β b L t ω x) =
      (fun x => spatialTest φ ψ x * centered N α β b L t ω x) + spatialTest φ ψ := by
    funext x
    rw [Pi.add_apply,centered]; ring
  rw [he,integral_add' (spatial_test_integrable hω ψ) hs,add_sub_cancel_right]

theorem centered_variance (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hb : 0 < b) (hL : b ≤ L) (hr : 0 < r)
    {X : Ω → H^{-r}(Space2)} (hX : Version P φ (centered N α β b L t) X)
    (ψ : 𝓢(Space2,ℂ)) :
    (∫⁻ ω, ‖realTest (-r) ψ (X ω)‖ₑ^2 ∂P) ≤
      (∫⁻ q, ‖realTest (-r) ψ ((heatInput hr φ H.pos).val q)‖ₑ^2) *
      ENNReal.ofReal (budget G ρ * (κ * (2-α))) := by
  have hm := tested_square (observed H.pos φ ψ) hN H hb hL
  have he : (∫⁻ q, ‖realTest (-r) ψ ((heatInput hr φ H.pos).val q)‖ₑ^2) =
      probeMass (observed H.pos φ ψ) := by
    simp_rw [eval_heat]
    rfl
  rw [he]
  exact le_trans (le_of_eq (lintegral_congr_ae ((centered_test hX ψ).mono fun _ h =>
    congrArg (fun x : ℝ => ‖x‖ₑ^2) h))) hm


end NonlinearEW.StrongSpace
