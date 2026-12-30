import NonlinearEW.PAMMoment

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


variable (m : Profile)

/-- First compensated heat kernel applied to a fixed profile. -/
def Profile.firstLink (m : Profile) (w : ℝ → ℝ≥0∞) (q : SpaceTime 2) :=
  fieldLink w 0 q (fun r _ => m.real r)

def Profile.first (m : Profile) (α : ℝ) (w : ℝ → ℝ≥0∞)
    (n : Measure (Atom (Space 2))) (q : SpaceTime 2) :=
  compInt (m.firstLink w q) (intensity 2 α) n

theorem first_pred (w : ℝ → ℝ≥0∞) (q : SpaceTime 2) :
    IsPredictableFun (m.firstLink w q) :=
  isPredictableFun_fieldLink _ _ _ (fun _ _ _ _ => rfl)

theorem first_meas {w : ℝ → ℝ≥0∞} (hw : Measurable w) (q : SpaceTime 2) :
    Measurable (uncurry (m.firstLink w q)) :=
  measurable_fieldLink hw 0 q (show Measurable (uncurry (fun r (_ : Measure (Atom (Space 2))) =>
    m.real r)) from m.real_meas.comp measurable_fst)

omit [IsSFiniteKernel N] in
theorem first_mass {w : ℝ → ℝ≥0∞} (hw : Measurable w) {c : ℝ}
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (q : SpaceTime 2) :
    (∫⁻ ω, ∫⁻ z, ‖m.firstLink w q z (N ω)‖ₑ ∂intensity 2 α ∂P) ≤
      ENNReal.ofReal c * m.val q * ENNReal.ofReal q.1 := by
  have he := lintegral_link_mul heat w 0 m.val (ν:=levyMeasure α) isTransitionDensity_heat
    hw m.heatFlow q (G:= fun _ => 1) measurable_const
  simp only [one_mul, hm, setLIntegral_const, Real.volume_Ioo, sub_zero] at he
  refine le_trans (b := ∫⁻ _ω : Ω, ∫⁻ z, link heat w 0 q z * m.val (z.1,z.2.1)
      ∂intensity 2 α ∂P) ?_ ?_
  · apply lintegral_mono fun ω => lintegral_mono fun z => ?_
    simp only [Profile.firstLink,fieldLink,Profile.real,eNorm_mul,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  · rw [lintegral_const,measure_univ,mul_one]
    exact he.le

omit [IsSFiniteKernel N] in
theorem first_int {w : ℝ → ℝ≥0∞} (hw : Measurable w) {c : ℝ}
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (q : SpaceTime 2) (hq : 0≤q.1) :
    (∫⁻ ω, ∫⁻ z, ‖m.firstLink w q z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (m.finite _ hq)) ENNReal.ofReal_ne_top) (first_mass m hw hm q)

theorem centered_power (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ‖(m.band α β a (N ω) q).toReal - m.real q‖ₑ^p ∂P) ≤
      ENNReal.ofReal (cost α β p T) * (4 * (ENNReal.ofReal m.size)^p) :=
  (centered_step m hN hα hβ ha ha1 hp hp2 q hq ht).trans
    (mul_le_mul' le_rfl (peak_bound m hN hα hβ ha ha1 hp hp2 hc))


/-- A second-order estimate for the actual positive PAM solution,
uniform over removal of the lower mark cutoff. -/
theorem nonlinear_power (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ‖(m.band α β a (N ω) q).toReal - m.real q -
      m.first α (weight β a (cutHeight β)) (N ω) q‖ₑ^p ∂P) ≤
      ENNReal.ofReal (cost α β p T) *
       (ENNReal.ofReal (cost α β p T) * (4 * (ENNReal.ofReal m.size)^p)) := by
  let w := weight β a (cutHeight β)
  let U := profileVersion α w 0 m.val (mass α β a (cutHeight β))
  let V := fun r (_ : Measure (Atom (Space 2))) => m.real r
  let D := fun r n => U r n - V r n
  let J := fieldLink w 0 q U
  let J₀ := m.firstLink w q
  have hw : Measurable w := measurable_weight β a (cutHeight β)
  have hmr := mass_nonneg hα hβ ha ha1
  have hml := lintegral_weight hα hβ ha ha1
  have hp0 := zero_lt_one.trans (hα.trans hp)
  have hU : Measurable (uncurry U) := measurable_profileVersion α hw _ _ m.heatFlow.measurable
  have hV : Measurable (uncurry V) := m.real_meas.comp measurable_fst
  have hD : Measurable (uncurry D) := hU.sub hV
  have hJ : Measurable (uncurry J) := measurable_fieldLink hw 0 q hU
  have hpJ : IsPredictableFun J := isPredictableFun_fieldLink _ _ _
    (profileVersion_add_dirac _ _ _ _ _)
  have hpD : IsPredictableFun (fieldLink w 0 q D) := by
    apply isPredictableFun_fieldLink
    intro r z n hr
    simp only [D,U,V,profileVersion_add_dirac _ _ _ _ _ r z n hr]
  have h₁ := lintegral_fieldLink_profile_ne_top hN hw m.heatFlow hmr hml q (m.finite q hq)
  have h₀ := first_int (P:=P) (N:=N) m hw hml q hq
  have hdiff : fieldLink w 0 q D = fun z n => J z n - J₀ z n := by
    funext z n
    simp only [J,J₀,Profile.firstLink,D,U,V,fieldLink,mul_sub]
  have hi : (∫⁻ ω, ∫⁻ z, ‖fieldLink w 0 q D z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ := by
    rw [hdiff]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁,h₀⟩) ?_
    have hml₁ : Measurable (fun ω => ∫⁻ z, ‖J z (N ω)‖ₑ ∂intensity 2 α) :=
      (((measurable_comp_kernel (N:=N) hJ).comp measurable_swap).eNorm).lintegral_prod_right'
    refine (lintegral_mono fun ω => ?_).trans (lintegral_add_left hml₁ _).le
    have hmz : Measurable (fun z => ‖J z (N ω)‖ₑ) :=
      (hJ.comp (measurable_id.prodMk measurable_const)).eNorm
    exact (lintegral_mono fun z => (show ‖J z (N ω) - J₀ z (N ω)‖ₑ ≤ _ from eNorm_sub_le)).trans
      (lintegral_add_left hmz _).le
  have he := ae_compInt_profile hN hw m.heatFlow hmr hml q hq (m.finite q hq)
  have ha₁ := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hJ (by simp) hpJ h₁
  have ha₀ := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) (first_meas m hw q)
    (by simp) (first_pred m w q) h₀
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (step hN hα hβ ha hp hp2 hD q hq ht hpD hi
    (by finiteness) ?_)
  · filter_upwards [he,ha₁,ha₀] with ω h ha1' ha0'
    rw [hdiff,compInt_sub ha1'.1 ha0'.1 ha1'.2 ha0'.2]
    dsimp only [J]
    rw [h]
    rfl
  · intro r hr hrt
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (centered_power m hN hα hβ ha ha1 hp hp2 hc r hr hrt)
    filter_upwards [ae_finitize_eq hN] with ω hω
    simp only [D,U,V,w,profileVersion,hω,Profile.band]

end White
end NonlinearEW
