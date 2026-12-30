import NonlinearEW.BandPoint

/-!
# The flat comparison on the original probability space

The initial profile is one. Working with this profile directly gives the
coefficient four in the large-mark term, independently of the test bound.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T : ℝ}

private theorem first_const (m : Profile) (c : ℝ≥0∞)
    (hm : ∀ r, 0 < r.1 → m.val r = c) (w : ℝ → ℝ≥0∞)
    (n : Measure Profile.Z) (q : SpaceTime 2) (α : ℝ) :
    m.first α w n q = c.toReal * Profile.flat.first α w n q := by
  have h (z : Profile.Z) : m.firstLink w q z n =
      c.toReal * Profile.flat.firstLink w q z n := by
    by_cases hz : 0 < z.1
    · simp [Profile.firstLink,fieldLink,Profile.real,hm (z.1,z.2.1) hz,Profile.flat,mul_comm]
    · simp [Profile.firstLink,fieldLink,link,hz]
  simp only [Profile.first,compInt,h,integral_const_mul,mul_sub]

theorem Probe.linear_flat (D : Probe) (α β a : ℝ) (n : Env) (x : Space 2) :
    D.data.linear α β a n x = D.h x *
      Profile.flat.first α (weightTop β a) n (D.t,x) := by
  have hh : D.data.o.terminal = D.h := funext fun x => mul_one (D.h x)
  unfold Data.linear Profile.firstAverage
  rw [hh,first_const _ 1 D.positive_profile,first_const _ 0 D.negative_profile]
  simp only [ENNReal.toReal_one, ENNReal.toReal_zero, one_mul, zero_mul, mul_zero, sub_zero]
  rfl

def Probe.flatCost (D : Probe) (α β p : ℝ) :=
  Profile.linearCost 1 D.bound (∫ x, ‖D.h x‖) α β p D.t

theorem Probe.bound_nonneg (D : Probe) : 0 ≤ D.bound :=
  (norm_nonneg _).trans (D.bounded 0)

theorem Probe.flatCost_nn (D : Probe) (hα : 1 < α) (hβ : 0 ≤ β)
    (hp : α < p) (hp₂ : p < 2) : 0 ≤ D.flatCost α β p :=
  Profile.linearCost_nn zero_le_one D.bound_nonneg
    (integral_nonneg fun _ => norm_nonneg _) hα hβ D.ht hp hp₂

theorem cut_comparison (D : Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 < β) (hp : α < p) (hp₂ : p < 2)
    (hc : cost α β p D.t ≤ 1/4) (k : ℕ) :
    eLpNorm (D.data.observationCut N α β k -
      fluctScale α β • signedCut D.data.o.asTest α N (invLevel k)) 1 P ≤
      ENNReal.ofReal (D.flatCost α β p) := by
  have ha := invLevel_pos k
  have h1 := inverse_le β k
  let G := Profile.flat.topResidual D.h D.t α β (invLevel k) N
  have hi : ∀ᵐ ω ∂P, Integrable (fun x => G (x,ω)) :=
    Profile.flat.topResidual_int hN hα hβ.le ha h1 D.measurable D.integrable D.bounded D.ht
  have he := Profile.flat.tested_l1 hN hα hβ.le ha h1 D.measurable D.integrable
    D.bounded D.ht hp hp₂ hc
  have hf := (D.data.observationCut_meas (N:=N) (α:=α) (β:=β) k).sub
    ((measurable_signedCut (N:=N) D.data.o.asTest α (invLevel k)).const_smul (fluctScale α β))
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) he
  filter_upwards [hi, D.data.linear_integral hN hα (hp.trans hp₂) hβ ha] with ω im ii
  have hcut : (fun x => D.data.cutField N α β k (x,ω)) =
      fun x => G (x,ω) + D.data.linear α β (invLevel k) (N ω) x := by
    funext x
    change D.h x * (D.data.uCut N α β k (D.t,x) ω - evolve (fun _ => 1) D.t x) = _
    rw [D.cut_field N α β k _ D.ht, heat_one D.ht,D.linear_flat]
    dsimp only [G, Profile.topResidual, Profile.step]
    rw [show Profile.flat.real (D.t,x) = 1 by simp [Profile.real,Profile.flat]]
    ring
  change ‖(∫ x, D.data.cutField N α β k (x,ω)) - fluctScale α β *
    signedCut D.data.o.asTest α N (invLevel k) ω‖ₑ = _
  rw [hcut, integral_add im ii.1, ii.2, add_sub_cancel_right]

theorem flat_comparison (D : Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 < β) (hp : α < p) (hp₂ : p < 2)
    (hc : cost α β p D.t ≤ 1/4)
    {X : Ω → ℝ} (hX : IsIntegral D.data.o.asTest α N P X) :
    (∫ ω, |mildObservation D N α β ω - X ω| ∂P) ≤
      D.flatCost α β p / fluctScale α β := by
  have hu := eLpNorm_L1_limit D.data.observation_meas (fun k => D.data.observationCut_meas k)
    (D.data.observation_l1 hN hα (hp.trans hp₂) hβ.le)
  have h := normalized_l1 D.data.observation_meas hX.meas (fluctScale_pos hα (hp.trans hp₂) hβ)
    (D.flatCost_nn hα hβ.le hp hp₂)
    (pass hu (hX.approx.comp inverse_levels) (cut_comparison D hN hα hβ hp hp₂ hc))
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [tested_mild_eq D hN hα hβ.le] with ω he
  rw [← he, ← D.normalization]
  rfl

end NonlinearEW.Flat
