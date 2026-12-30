import NonlinearEW.PositiveObservations

/-!
# Comparing the centered variables for a finite family

The first estimate uses the stable normalization. The second compares
the square-integrable chaos with the common latest-vertex approximation.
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
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}

namespace Observations
variable (a : ι → Input T H V) (c : ι → ℝ)
variable {R : ℝ}


structure Bounds (H V R : ℝ) (c : ι → ℝ) : Prop where
  sup : 0 ≤ H
  mass : 0 ≤ V
  coeff : ∑ i, |c i| ≤ R

theorem Bounds.nn (h : Bounds H V R c) : 0 ≤ R := coefficients_nn h.coeff

theorem Bounds.sign (h : Bounds H V R c) : ∑ j, |signs c j| ≤ 2*R :=
  signs_bound c h.coeff

def bound (H R : ℝ) := 2*R*H^2
def slice (H V R : ℝ) := bound H R * (2*R*(H*V))
def together := assembly (fun j => (data a j).factor) (signs c)

theorem endpoint (h : Bounds H V R c) :
    Endpoint T (together a c) (bound H R) (2*R*(H*V)) :=
  uniform_endpoint (data a) (h.sign c) h.sup h.mass

theorem control (h : Bounds H V R c) :
    Control T (together a c) (bound H R) (slice H V R) :=
  (endpoint a c h).control

theorem area_eq (h : Bounds H V R c) :
    area (together a c) 0 T = energy a c := by
  rw [(endpoint a c h).area,energy,kernel_split]
  rfl

theorem centered_X_int (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Integrable (centered P (X a c N α β) (White.fluctScale α β)) P :=
  ((X_int a c hN r.alpha r.setup.upper r.setup.beta.le).sub (integrable_const _)).div_const _

theorem centered_Y_mem (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    MemLp (centered P (Y a c hN r) (√(κ*(2-α)))) 2 P := by
  unfold centered
  simp only [div_eq_mul_inv]
  exact ((Y_mem a c hN r).sub (memLp_const _)).mul_const _

theorem first (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    (∫ ω, |centered P (X a c N α β) (White.fluctScale α β) ω -
        centered P (Y a c hN r) (√(κ*(2-α))) ω| ∂P) ≤
      2*R * sampleCost G ρ T D c₀ H V * smallScale (2-α) := by
  have hw := r.tuned.region
  have hs := sum_l1
    (fun i => (data a i).Xscaled_int hN r.alpha r.setup.upper r.setup.beta.le)
    (fun i => ((data a i).Yscaled_mem hN (r.sample _)).integrable (by norm_num))
    (fun i => (data a i).first_error hN r) (signs c)
  have hc := sampleCost_nn x.d hw.horizon h.sup h.mass G ρ c₀
  refine le_trans (le_of_eq ?_) (hs.trans (mul_le_mul_of_nonneg_right
    (combined_const_le (h.sign c) hc) r.tuned.step.le))
  apply integral_congr_ae
  filter_upwards [X_components a c hN r.alpha r.setup.upper r.setup.beta.le] with ω hx
  rw [hx,Y_components]

theorem second (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Normal.v P (fun ω => centered P (Y a c hN r) (√(κ*(2-α))) ω -
      scaled hN r.setup (control a c h) r.tuned.region ω) ≤
      (2*R)^2 * (x.travel G ρ (β*L) T K H V * smallScale (2-α)) := by
  have hs := uniform_scaled (data a) (h.sign c) h.sup h.mass hN r
  have hw := r.tuned.region
  have hp := x.travel_nn r.tuned.tail.constant.le hw.horizon.le h.sup h.mass G ρ (β*L)
  have he := sum_v
    (fun i => ((data a i).Yscaled_mem hN (r.sample _)).sub
      (scaled_L2 hN r.setup (data a i).endpoint.control hw))
    (h.sign c) (mul_nonneg hp r.tuned.step.le) (fun i => (data a i).second_error hN r)
  refine le_trans (le_of_eq ?_) he
  apply integral_congr_ae
  filter_upwards [hs] with ω hx
  dsimp only [Pi.sub_apply]
  rw [Y_components]
  change scaled hN r.setup (control a c h) r.tuned.region ω = _ at hx
  simp only [hx,mul_sub,Finset.sum_sub_distrib]

end Observations
end NonlinearEW.Positive
