import NonlinearEW.ExpansionContraction

/-! Duality for the sum of all chaos orders above two on a finite band. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)

def cubicJump (α β a b : ℝ) :=
  lastJump D α a b (fun r n => pre α β a b r n - 1 - prior α β a b r n)

def centeredLink (α β a b : ℝ) (r : SpaceTime 2) :=
  fieldLink (weight β a b) 0 r (fun u n => pre α β a b u n - 1)

lemma centered_eq (α β a b : ℝ) (r : SpaceTime 2) :
    centeredLink α β a b r = fun z n =>
      fieldLink (weight β a b) 0 r (pre α β a b) z n -
        flat.firstLink (weight β a b) r z n := by
  funext z n
  simp only [centeredLink,fieldLink,firstLink,Profile.real,show ∀ u, flat.val u = 1 from fun _ => rfl,
    ENNReal.toReal_one,mul_sub]

include hN hα hβ ha hb in
lemma centered_first {r : SpaceTime 2} (hr : 0 ≤ r.1) :
    First N P α (centeredLink α β a b r) := by
  rw [centered_eq]
  exact (field_first hN hα hβ.le ha hb r).sub (prior_first N P hα hβ.le ha hb r hr)

include hN hα hβ ha hb in
lemma centered_ae {r : SpaceTime 2} (hr : 0 ≤ r.1) :
    ∀ᵐ ω ∂P, pre α β a b r (N ω) - 1 - prior α β a b r (N ω) =
      compInt (centeredLink α β a b r) (intensity 2 α) (N ω) := by
  have hi := (field_first hN hα hβ.le ha hb r).sub_ae
    (prior_first N P hα hβ.le ha hb r hr) hN
  filter_upwards [field_ae hN hα hβ.le ha hb hr,prior_ae hN β a b,hi] with ω hf hp hs
  rw [hf,hp r,centered_eq,hs]
  rfl

variable {F : ℝ → ℝ}
include hN hα h₂ hβ ha hb in
lemma cubic_slice (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) (z : Z) :
    (∫ ω, cubicJump D α β a b z (N ω) *
        (F (J D α a b (N ω) + q D α a b z) - F (J D α a b (N ω))) ∂P) =
      ∫ y, K D α β a b z y * ∫ ω, (pre α β a b (y.1,y.2.1) (N ω)-1) *
        delta F (q D α a b z) (q D α a b y) (J D α a b (N ω)) ∂P ∂intensity 2 α := by
  by_cases hz : 0 ≤ z.1
  · let H := fun x => F (x + q D α a b z) - F x
    have hm : Measurable H := (hF.comp (measurable_id.add_const _)).sub hF
    have h := (centered_first hN hα hβ ha hb (r:=(z.1,z.2.1)) hz).dual hN (q_meas D α a b)
      (q_int D hα h₂ ha hb) hm (delta_bound hB _)
    have he := integral_congr_ae ((centered_ae hN hα hβ ha hb (r:=(z.1,z.2.1)) hz).mono
      (fun ω h => congrArg (· * H (J D α a b (N ω))) h))
    simp only [cubicJump,lastJump,mul_assoc,integral_const_mul]
    rw [he,J,h,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [K,centeredLink,fieldLink,delta,H,mul_assoc,integral_const_mul]
  · have hq : q D α a b z = 0 := by
      simp [q,Stein.product,Flat.Probe.phi,not_lt.mpr (lt_of_not_ge hz).le]
    simp [cubicJump,lastJump,K,hq]

include hN hα h₂ hβ ha hb in
lemma cubic_identity (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) :
    (∫ ω,(Y D N α β a b ω-J D α a b (N ω)-R D α β a b (N ω)) *
      F (J D α a b (N ω)) ∂P) =
      ∫ z, ∫ y, K D α β a b z y * ∫ ω, (pre α β a b (y.1,y.2.1) (N ω)-1) *
        delta F (q D α a b z) (q D α a b y) (J D α a b (N ω)) ∂P
          ∂intensity 2 α ∂intensity 2 α := by
  have hi := (tail_first D hN hα h₂ hβ.le ha hb).sub
    ((K_pair D hα h₂ hβ.le ha hb).first hN)
  rw [cubic_eq] at hi
  have he := integral_congr_ae ((cubic_ae D hN hα h₂ hβ ha hb).mono
    (fun ω h => congrArg (· * F (J D α a b (N ω))) h))
  exact he.trans ((hi.dual hN (q_meas D α a b) (q_int D hα h₂ ha hb)
    hF hB).trans (integral_congr_ae (ae_of_all _
      (cubic_slice D hN hα h₂ hβ ha hb hF hB))))

end NonlinearEW.Sharp.Expansion
