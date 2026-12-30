import NonlinearEW.StrongSpaceMain
import NonlinearEW.SobolevSquareLocal

/-!
# Simultaneous identification on every smooth compact localization
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions

lemma localL2_iff {v : Local Space2 r} :
    LocalL2 v ↔ SquareLocal (distribution v) := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,hf,fun ψ => he (compact ψ)⟩
  rintro ⟨f,hf,he⟩
  refine ⟨f,hf,fun ψ => ?_⟩
  rw [← distribution_compact]
  exact he _

lemma localL2_iff_cutoffs {v : Local Space2 r} :
    LocalL2 v ↔ ∀ φ, HasDensity φ v := by
  rw [localL2_iff,squareLocal_iff_cutoffs]
  rfl

lemma localL2_iff_zero {v : Local Space2 r} :
    LocalL2 v ↔ ∃ w : Local Space2 0, distribution w = distribution v :=
  localL2_iff.trans (squareLocal_iff_zero _)

lemma localize_rep (hr : 0 ≤ r) {v : Local Space2 (-r)} {u : Space 2 → ℝ}
    (hv : ∀ j, Represents (spatial (window Space2 j) u) (v.val j)) (φ : Cutoff Space2) :
    Represents (spatial φ u) (localize hr φ v) := by
  let j := level φ
  obtain ⟨C,hC⟩ := φ.smooth.continuous.bounded_above_of_compact_support φ.compact
  have he (x : Space2) : φ.val x * (window Space2 j).val x = φ.val x := by
    by_cases hx : φ.val x = 0
    · rw [hx,zero_mul]
    have hw := (eventually_atTop.mp (window_exhausts φ.compact)).choose_spec
      j le_rfl x (subset_tsupport _ hx)
    rw [hw,mul_one]
  have hm (x : Space2) : (φ.val x : ℂ) * spatial (window Space2 j) u x = spatial φ u x := by
    rw [spatial,spatial,←Complex.ofReal_mul,←mul_assoc,he]
  constructor
  · have hi := (hv j).int.bdd_mul (show AEStronglyMeasurable
        (fun x => Complex.ofReal (φ.val x)) volume from
        (Complex.continuous_ofReal.comp φ.smooth.continuous).aestronglyMeasurable)
      (c:=C) (ae_of_all _ fun x => by rw [Complex.norm_real]; exact hC x)
    exact hi.congr (ae_of_all _ hm)
  intro ψ
  rw [localize,test_apply,op_toDistr,Cutoff.multiply_apply]
  change test (-r) (φ.times ψ) (v.val j) = _
  rw [(hv j).eval]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Cutoff.times_apply,smul_eq_mul,smul_eq_mul,Complex.real_smul,
    mul_comm (φ.val x : ℂ),mul_assoc,hm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma all_cutoffs (hr : 0 ≤ r) {X : Ω → Local Space2 (-r)} {u : Ω → Space 2 → ℝ}
    (hX : LocalVersion P u X) :
    ∀ᵐ ω ∂P, ∀ φ, Represents (spatial φ (u ω)) (localize hr φ (X ω)) := by
  filter_upwards [ae_all_iff.mpr fun j => (hX.window j).rep] with ω hω
  exact localize_rep hr hω

lemma version_cutoff (hr : 0 ≤ r) {X : Ω → Local Space2 (-r)} {u : Ω → Space 2 → ℝ}
    (hX : LocalVersion P u X) (φ : Cutoff Space2) :
    Version P φ u (localize hr φ ∘ X) :=
  ⟨(continuous_localize hr φ).measurable.comp hX.meas,
    (all_cutoffs hr hX).mono fun _ hw => hw φ⟩

end NonlinearEW.StrongSpace
