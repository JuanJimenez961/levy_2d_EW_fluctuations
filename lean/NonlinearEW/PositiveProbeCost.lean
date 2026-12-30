import NonlinearEW.PositiveAssembly

/-!
# First-moment error for an actual flat spatial observation
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]


def testConstant (T : ℝ) := (16*badConstant 0 T + 4*(1+T))*T

theorem testConstant_pos (hT : 0 < T) : 0 < testConstant T := by
  have := badConstant_pos zero_lt_one hT
  unfold testConstant
  positivity

theorem approx_upper (hw : Ordered.AdmissibleData α β L t T κ G) :
    Ordered.approximationRate .free α κ (β*L) T ≤ testConstant T * κ * (2-α)^2 := by
  have hT := hw.pos.trans_le hw.horizon
  have hk := hw.lambda
  have hb := badConstant_pos zero_lt_one hT
  have hl := Real.rpow_le_one_of_one_le_of_nonpos
    ((minimumCap_one T G).trans hw.cap) (sub_nonpos.mpr hw.alpha.le)
  rw [Ordered.approximationRate,signedFactor,ite_eq_left rfl,testConstant]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ?_ hl)
    (show 0 ≤ T * (2-α)^2 by positivity)).trans_eq ?_
  · positivity
  · ring

theorem prepare_data (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (hm : minimumCap T G ≤ β*L) (ht : 0 < t) (ht' : t ≤ T) :
    Ordered.AdmissibleData α β L t T κ G :=
  ⟨⟨by linarith [w.small],h.upper,h.beta,hm,ht,ht',h.coupling,w.bound⟩,w.inside,w.denominator⟩

theorem probe_testFull (D : Flat.Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    Ordered.testFull N α β D.t Profile.flat.val D.h =ᵐ[P]
      fun ω => (∫ x, D.h x) + D.data.observation N α β ω := by
  filter_upwards [(D.data.field_int hN ha ha' hβ).prod_left_ae] with ω hω
  change _ = _ + ∫ x, D.data.obsField N α β (x,ω)
  rw [← integral_add D.integrable hω,Ordered.testFull,Ordered.test]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change D.h x * Profile.flat.full N α β (D.t,x) ω =
    D.h x + D.h x * (D.data.u N α β (D.t,x) ω - evolve (fun _ => 1) D.t x)
  rw [D.field N α β (D.t,x) D.ht,Flat.heat_one D.ht]
  ring

theorem probe_cost_enorm (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (D : Flat.Probe) (hw : Ordered.AdmissibleData α β L D.t T κ G) :
    (∫⁻ ω, ‖D.data.observation N α β ω -
      unrestricted hN h (probe_endpoint D hw.horizon).control w ω‖ₑ ∂P) ≤
      ENNReal.ofReal (probeMass D * (testConstant T * κ * (2-α)^2)) := by
  have hm := probe_mass D
  have he := (hw.spatial_approx hN Profile.flat (probe_ends D)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (hm.trans_ne ENNReal.ofReal_ne_top)).2.2.2.1
  rw [hm] at he
  rw [ENNReal.ofReal_mul (probe_endpoint D hw.horizon).mass_nn]
  refine le_trans ?_ (he.trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (approx_upper hw)) _))
  apply lintegral_mono_ae
  filter_upwards [probe_testFull D hN hw.alpha h.upper h.beta.le] with ω hω
  rw [hω,probe_spatial hN h w D hw,add_sub_add_left_eq_sub,← ofReal_norm,← ofReal_norm,norm_sub_rev]

theorem probe_cost (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (D : Flat.Probe) (hw : Ordered.AdmissibleData α β L D.t T κ G) :
    (∫ ω, |D.data.observation N α β ω -
      unrestricted hN h (probe_endpoint D hw.horizon).control w ω| ∂P) ≤
      probeMass D * (testConstant T * κ * (2-α)^2) := by
  have hi := D.data.observation_int hN hw.alpha h.upper h.beta.le
  have hi' := (Lp.memLp (unrestricted hN h (probe_endpoint D hw.horizon).control w)).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hp := (probe_endpoint D hw.horizon).mass_nn
  have hc := testConstant_pos w.horizon
  have hk := w.lambda
  have he := ofReal_integral_eq_lintegral_ofReal (hi.sub hi').abs
    (ae_of_all _ fun _ => abs_nonneg _)
  simp only [Pi.sub_apply] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),he]
  simp only [← Real.norm_eq_abs,ofReal_norm]
  exact probe_cost_enorm hN h w D hw

end NonlinearEW.Positive
