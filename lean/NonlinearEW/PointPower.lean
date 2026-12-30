import NonlinearEW.PointFatou

/-! An explicit bound, uniform over all couplings and all indices in (1,2). -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}

attribute [local irreducible] current before
variable {k : ℕ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
  (hH : 0 < H) (hR : 0 < R) (hs : s ∈ Ioo 0 t)
  (hb : invLevel k ≤ Stein.cutoff α / (fluctScale α β * H))

lemma height_lower (ha : 1 < α) (hα : α < 2) (hd : 0 < δ) (hd' : δ ≤ 1) :
    δ^2/(1+8*Real.pi) ≤ height δ ^ (α-1) := by
  have hi := height_pos hd
  rcases le_total (height δ) 1 with h|h
  · exact le_trans (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity : 0 < 8*Real.pi)
        (by linarith : 8*Real.pi ≤ 1+8*Real.pi))
      (Real.self_le_rpow_of_le_one hi.le h (by linarith))
  refine le_trans ?_ (Real.one_le_rpow h (sub_nonneg.mpr ha.le))
  exact (div_le_one (by positivity : 0 < 1+8*Real.pi)).mpr (by nlinarith [Real.pi_pos])

def powerConst := 8*(2*37^2*38)*128*(1+8*Real.pi)

lemma powerConst_pos : 0 < powerConst := by unfold powerConst; positivity

lemma cost_bound {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    Root.cost (36/v) * v^3 ≤ 2*37^2*38 := by
  have he : Root.cost (36/v) * v^3 = 2*(v+36)^2*(2*v+36) := by
    unfold Root.cost
    field_simp
  rw [he]
  gcongr <;> linarith

theorem score_one (P : Measure Ω) [IsProbabilityMeasure P] (N : Kernel Ω (Jump 2))
    [IsSFiniteKernel N] (α β : ℝ) (q : SpaceTime 2) : Thinning.score P N α β q ≤ 1 := by
  have hi : Integrable (fun ω => min (Profile.flat.full N α β q ω) 1) P := by
    refine (integrable_const (1:ℝ)).mono'
      ((Profile.flat.full_at q).min measurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Profile.flat.full_nonneg _ _) zero_le_one)]
    exact min_le_right _ _
  simpa only [Thinning.score,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (1:ℝ)) (fun ω => min_le_right _ _)

include hN hα h₂ hβ in
theorem score_power (ht : 0 < t) (x : Space 2) :
    (Thinning.score P N α β (t,x))^6 *
      (t^(2-α) * NonlinearEW.g α (strength α β)) ≤ powerConst := by
  let v := Thinning.score P N α β (t,x)
  have hv' : v ≤ 1 := score_one _ _ _ _ _
  rcases (Thinning.score_nn P N α β (t,x)).eq_or_lt with h|hv
  · rw [← h,zero_pow (by decide : 6 ≠ 0),zero_mul]
    exact powerConst_pos.le
  change 0 < v at hv
  let Z := NonlinearEW.g α (strength α β)
  have hz : 0 < Z := g_pos h₂ (strength_pos hα hβ)
  have hp := score_bound hN hα h₂ hβ (by positivity : 0 < 36/v) ht
    (by positivity : 0 < v/8) x
  have hd := height_lower hα h₂ (by positivity : 0 < v/8) (by linarith)
  have he : Thinning.score P N α β (t,x) - 9/(36/v) - 2*(v/8) = v/2 := by
    change v - _ - _ = _
    field_simp
    ring
  rw [he] at hp
  have hl : v/2 * ((v/8)^2/(1+8*Real.pi) * t^(2-α)) * Z ≤ 8*Root.cost (36/v) := by
    refine le_trans ?_ hp
    change _ ≤ _ * Z
    gcongr
  calc
    _ = (v/2 * ((v/8)^2/(1+8*Real.pi) * t^(2-α)) * Z) * v^3 * 128 * (1+8*Real.pi) := by
      change v^6 * (_ * Z) = _
      field_simp
      ring
    _ ≤ 8 * Root.cost (36/v) * v^3 * 128 * (1+8*Real.pi) := by gcongr
    _ ≤ powerConst := by
      rw [mul_assoc 8 (Root.cost _) _,powerConst]
      gcongr 8 * ?_ * 128 * (1+8*Real.pi)
      exact cost_bound hv hv'

end Point
end NonlinearEW.Compensator
