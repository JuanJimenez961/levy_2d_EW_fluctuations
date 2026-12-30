import NonlinearEW.PositiveNormalBounds

/-!
# Quantitative normal approximation for all bounded signed observations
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


def S (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :=
  tunedSum hN r.setup (control a c h) r.tuned

def nearCost (x : Mesh q A D E) (G ρ M T K H V R : ℝ) :=
  3*x.precision G ρ M T K * slice H V R + 2*(2*R)^2*x.travel G ρ M T K H V

def fourthBound (G ρ T c₀ H V R : ℝ) :=
  3*(T*slice H V R*ceilingCoeff G ρ)^2 +
    costFactor G ρ T (bound H R) (slice H V R) c₀ ^ 4

def normalBound (G ρ T c₀ H V R : ℝ) :=
  normalConstant * costFactor G ρ T (bound H R) (slice H V R) c₀

def linearBound (x : Mesh q A D E) (G ρ M T K c₀ H V R : ℝ) :=
  2*R * sampleCost G ρ T D c₀ H V +
    (√((2*R)^2*x.travel G ρ M T K H V) + 1) +
    (1+Stein.m 1) * x.dev G ρ M T K (slice H V R) + normalBound G ρ T c₀ H V R

theorem normalBound_pos (G ρ T c₀ H V R : ℝ) :
    0 < normalBound G ρ T c₀ H V R :=
  mul_pos normalConstant_pos (costFactor_pos ..)

theorem S_centered (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Centered P (S a c h hN r) :=
  tuned_centered hN r.setup (control a c h) r.tuned

theorem S_close (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Normal.v P (fun ω => S a c h hN r ω -
        centered P (Y a c hN r) (√(κ*(2-α))) ω) +
      |Normal.v P (S a c h hN r) - variance κ * energy a c| ≤
        nearCost x G ρ (β*L) T K H V R * smallScale (2-α) := by
  have hs := S_centered a c h hN r
  have h₂ := (memLp_two_iff_integrable_sq hs.meas.aestronglyMeasurable).mpr hs.second
  have g := control a c h
  have he := v_split h₂ (scaled_L2 hN r.setup g r.tuned.region) (centered_Y_mem a c hN r)
  have he₂ := second a c h hN r
  have hv := tuned_variance hN r.setup g r.tuned
  rw [area_eq a c h] at hv
  refine (add_le_add (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (tuned_residual hN r.setup g r.tuned) (le_trans (le_of_eq ?_) he₂))
    (by norm_num))) hv).trans_eq ?_
  · apply integral_congr_ae
    exact ae_of_all _ fun _ => sub_sq_comm _ _
  · unfold nearCost
    ring

theorem S_fourth (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    Normal.q P (S a c h hN r) ≤ fourthBound G ρ T c₀ H V R :=
  tuned_fourth hN r.setup (control a c h) r.tuned

theorem S_distance (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    wassersteinOne (P.map (S a c h hN r))
        (gaussianReal 0 (Normal.v P (S a c h hN r)).toNNReal) ≤
      ENNReal.ofReal (normalBound G ρ T c₀ H V R * (2-α)^E) :=
  gaussian_distance (S_centered a c h hN r).int (v_nn ..)
    fun _ hf => tuned_normal hN r.setup (control a c h) r.tuned hf

theorem X_lip (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) (he : 1 ≤ E)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (centered P (X a c N α β) (White.fluctScale α β) ω) ∂P) -
      target (√(variance κ * energy a c)) f| ≤
        linearBound x G ρ (β*L) T K c₀ H V R * √(smallScale (2-α)) := by
  have w := r.tuned.region
  have g := control a c h
  have hx := centered_X_int a c hN r
  have hy := centered_Y_mem a c hN r
  have hz := scaled_L2 hN r.setup g w
  have hA := x.travel_nn r.tuned.tail.constant.le w.horizon.le h.sup h.mass G ρ (β*L)
  have h₁ := (lip_diff hx (hy.integrable (by norm_num)) hf).trans (first a c h hN r)
  have h₂ := second a c h hN r
  rw [← mul_assoc] at h₂
  have h₂' := (lip_diff (hy.integrable (by norm_num)) (hz.integrable (by norm_num)) hf).trans
    (v_to_abs (hy.sub hz) (mul_nonneg (sq_nonneg _) hA) r.tuned.step h₂)
  have h₃ := scaled_normal hN r.setup g r.tuned hf
  rw [area_eq a c h] at h₃
  exact four_terms r.tuned.step r.small (r.power_le he)
    (mul_nonneg (mul_nonneg (by norm_num) (h.nn c))
      (sampleCost_nn x.d w.horizon h.sup h.mass G ρ c₀))
    (normalBound_pos ..).le h₁ h₂' h₃

theorem X_distance (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) (he : 1 ≤ E) :
    wassersteinOne (P.map (centered P (X a c N α β) (White.fluctScale α β)))
        (gaussianReal 0 (variance κ * energy a c).toNNReal) ≤
      ENNReal.ofReal (linearBound x G ρ (β*L) T K c₀ H V R * √(smallScale (2-α))) :=
  gaussian_distance (centered_X_int a c hN r)
    (mul_nonneg (variance_pos r.tuned.region.below_critical).le
      (integral_nonneg fun _ => sq_nonneg _))
    fun _ hf => X_lip a c h hN r he hf

end Observations
end NonlinearEW.Positive
