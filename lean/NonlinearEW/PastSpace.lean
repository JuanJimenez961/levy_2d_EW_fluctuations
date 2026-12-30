import NonlinearEW.PastSlice

/-! Integration of the lower bound over space, time and probability. -/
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
  (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)

def clip (D : Flat.Probe) (α β a H : ℝ) (m : Compensator.Env 2) (q : SpaceTime 2) :=
  min (psi D α β a m q) H

include hN hα hβ hn hH in
theorem clip_int (ha : 0 < a) :
    Integrable (fun u : Ω × SpaceTime 2 => clip D α β a H (N u.1) u.2) (P.prod volume) := by
  refine (psi_int D hN hα hβ.le ha).mono'
    ((psi_meas D N α β a).min (measurable_const (a:=H))).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs,clip,abs_of_nonneg (le_min (psi_nn D hn _ _ _ _ _) hH.le)]
  exact min_le_left _ _

include hN hα hβ hn hH in
theorem saved_int (ha : 0 < a) (R : ℝ) :
    Integrable (fun u : Ω × SpaceTime 2 => saved D α β a H R (N u.1) u.2) (P.prod volume) :=
  (clip_int D hN hα hβ hn hH ha).add (excess_int D hn hH.le hN hα hβ.le ha R)

include hN hα h₂ hβ hn hH hR in
theorem averaged (k : ℕ) :
    D.t * (mass D - (mass D/R + fluctScale α β) *
      (1 + ∫ ω, |value D α β (invLevel k) (N ω)| ∂P)) ≤
      ∫ ω, ∫ q, saved D α β (invLevel k) H R (N ω) q ∂volume ∂P := by
  let F := saved D α β (invLevel k) H R
  let B := fun (s : ℝ) ω => ∫ y, F (N ω) (s,y)
  let M := mass D/R + fluctScale α β
  let m := 1 + ∫ ω, |value D α β (invLevel k) (N ω)| ∂P
  have hi := saved_int D hN hα hβ hn hH (invLevel_pos k) R
  have hi' : Integrable (fun u : (Ω × ℝ) × Space 2 => F (N u.1.1) (u.1.2,u.2))
      ((P.prod volume).prod volume) :=
    (measurePreserving_prodAssoc P volume volume).integrable_comp_of_integrable hi
  have hB : Integrable (uncurry (flip B)) (P.prod volume) := hi'.integral_prod_left
  have he : (∫ ω, ∫ q, F (N ω) q ∂volume ∂P) = ∫ s, ∫ ω, B s ω ∂P := by
    refine Eq.trans ?_ (integral_integral_swap (f:=flip B) hB)
    refine integral_congr_ae ?_
    filter_upwards [hi.prod_right_ae] with ω hw
    exact integral_prod _ hw
  rw [he]
  have he' : D.t * (mass D - M*m) =
      ∫ s in Ioo 0 D.t, (mass D - M*m) ∂volume := by
    rw [setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal D.ht.le,
      smul_eq_mul]
  rw [he']
  have h₁ := hB.integral_prod_right
  refine le_trans (b:=∫ s in Ioo 0 D.t, ∫ ω, B s ω ∂P)
    (setIntegral_mono_ae_restrict (integrable_const _) h₁.integrableOn ?_)
    (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun s => integral_nonneg fun ω =>
        integral_nonneg fun y => saved_nn D hn hH _ _ _ _ _ _) h₁)
  have hj := ready D hN hα hβ.le (invLevel_pos k)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hB.prod_left_ae] with s hs hBs
  let Z := fun ω => before α (flowJump D α β (invLevel k)) s (N ω)
  have hz : Integrable Z P := (hj.current_int hN s).congr (hj.fixed_time hN s)
  have hzp : (∫ ω, |Z ω| ∂P) ≤ m :=
    (Root.past_le hj hN hs.1 hs.2.le).trans_eq (congrArg (1+·) (integral_congr_ae
      ((terminal D hN hα hβ.le (invLevel_pos k)).mono fun ω hw => congrArg abs hw)))
  have hp : 0 ≤ M := add_nonneg (div_nonneg (mass_nn D hn) hR.le) (fluctScale_pos hα h₂ hβ).le
  have hlo := integral_mono_ae ((integrable_const (mass D)).sub (hz.abs.const_mul M))
    hBs (saved_bound D hN hα h₂ hβ hn hH hR k hs)
  simp only [Pi.sub_apply] at hlo
  rw [integral_sub (integrable_const _) (hz.abs.const_mul M),integral_const,probReal_univ,
    one_smul,integral_const_mul] at hlo
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hzp hp) _).trans hlo

end NonlinearEW.Compensator
