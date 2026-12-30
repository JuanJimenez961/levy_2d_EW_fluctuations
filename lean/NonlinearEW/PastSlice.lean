import NonlinearEW.PastTerminal

/-! The mass of an intermediate heat profile, tested against the backward
heat evolution of the terminal function. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe) {H R : ℝ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)

def mass (D : Flat.Probe) := ∫ x, D.h x

def stepUnit (k : ℕ) (hs : 0 ≤ s) : Cells.UnitField P where
  val u := Profile.flat.step N α β (s,u.1) k u.2
  meas := by
    have h := (Profile.flat.top_meas (N:=N) (α:=α) (β:=β) (a:=invLevel k)).comp
      (show Measurable (fun u : Space 2 × Ω => ((s,u.1),u.2)) by fun_prop)
    exact h.ennreal_toReal
  nn _ := ENNReal.toReal_nonneg
  int x := Profile.flat.step_int (q:=(s,x)) hN hα hβ.le hs k
  mean x := (Profile.flat.step_mean (q:=(s,x)) hN hα hβ.le hs k).trans ENNReal.toReal_one

include hN hα h₂ hβ in
lemma mass_eq (hn : ∀ x, 0 ≤ D.h x) (k : ℕ) (hs : s ∈ Ioo 0 D.t) :
    ∀ᵐ ω ∂P, Integrable (fun y => psi D α β (invLevel k) (N ω) (s,y)) ∧
      (∫ y, psi D α β (invLevel k) (N ω) (s,y)) = mass D +
        fluctScale α β * before α (flowJump D α β (invLevel k)) s (N ω) := by
  let B := earlier D s hs
  let X := stepUnit hN hα hβ k hs.1.le
  have he := pre_eval D (B:=B) (earlier_eq D hs hn α β (invLevel k))
    hN hα hβ.le (invLevel_pos k)
  have hi := (X.prod_integrable B.h B.measurable B.integrable).prod_left_ae
  filter_upwards [ae_finitize_eq hN, he, hi] with ω hf hp hw
  have hv : (fun y => psi D α β (invLevel k) (N ω) (s,y)) =
      (fun y => B.h y * ((Profile.flat.top α β (invLevel k) (N ω) (s,y)).toReal)) := by
    funext y
    rw [psi,Flat.Probe.phi,ite_eq_left hs]
    simp only [pre,profileVersion,hf]
    rfl
  rw [hv]
  change Integrable (fun y => B.h y * (Profile.flat.top α β (invLevel k) (N ω) (s,y)).toReal) at hw
  refine ⟨hw,?_⟩
  change before α (flowJump D α β (invLevel k)) s (N ω) = value B α β (invLevel k) (N ω) at hp
  rw [hp, value, mul_div_cancel₀ _ (fluctScale_pos hα h₂ hβ).ne']
  have hm : (∫ y, B.h y) = mass D :=
    evolve_mass D.measurable D.integrable (sub_pos.mpr hs.2)
  simp only [mul_sub, mul_one]
  change _ = mass D + ∫ y, B.h y * (Profile.flat.top α β (invLevel k) (N ω) (s,y)).toReal - B.h y
  rw [integral_sub hw B.integrable,hm,add_sub_cancel]

def saved (D : Flat.Probe) (α β a H R : ℝ) (m : Compensator.Env 2) (q : SpaceTime 2) :=
  min (psi D α β a m q) H + excess D α β a H R m q

lemma saved_nn (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (α β a R : ℝ)
    (m : Compensator.Env 2) (q : SpaceTime 2) :
    0 ≤ saved D α β a H R m q :=
  add_nonneg (le_min (psi_nn D hn _ _ _ _ _) hH.le) (excess_nn D _ _ _ _ _ _ _)

lemma mass_nn (hn : ∀ x, 0 ≤ D.h x) : 0 ≤ mass D := integral_nonneg hn

include hN hα h₂ hβ in
lemma saved_bound (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)
    (k : ℕ) (hs : s ∈ Ioo 0 D.t) :
    ∀ᵐ ω ∂P, mass D - (mass D/R + fluctScale α β) *
        |before α (flowJump D α β (invLevel k)) s (N ω)| ≤
      ∫ y, saved D α β (invLevel k) H R (N ω) (s,y) := by
  have hμ := mass_nn D hn
  have ha := fluctScale_pos hα h₂ hβ
  filter_upwards [mass_eq D hN hα h₂ hβ hn k hs] with ω h
  let v := before α (flowJump D α β (invLevel k)) s (N ω)
  by_cases hv : |v| ≤ R
  · have he (y : Space 2) : saved D α β (invLevel k) H R (N ω) (s,y) =
        psi D α β (invLevel k) (N ω) (s,y) := by
      rw [saved,excess,ite_eq_left hv]
      ring
    simp_rw [he]
    rw [h.2]
    change mass D - (mass D/R + fluctScale α β) * |v| ≤ mass D + fluctScale α β * v
    nlinarith [neg_le_abs v, mul_nonneg (div_nonneg hμ hR.le) (abs_nonneg v)]
  refine le_trans ?_ (integral_nonneg fun y => saved_nn D hn hH _ _ _ _ _ _)
  rw [sub_nonpos]
  exact le_trans (b:=(mass D/R) * R) (div_mul_cancel₀ _ hR.ne').symm.le
    (mul_le_mul (le_add_of_nonneg_right ha.le) (le_of_not_ge hv) hR.le
      (add_nonneg (div_nonneg hμ hR.le) ha.le))

end NonlinearEW.Compensator
