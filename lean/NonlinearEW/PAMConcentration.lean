import NonlinearEW.CellAverages

/-!
# Log-concavity of the CDF and the small-ball bound for the flat PAM

The test is any nonnegative integrable function. The last two results apply
this statement to the fluctuation with the normalization of the paper.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open White White.Cutoff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {p L t : ℝ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 < L)
open Concentration

def Response.unit (b : Response α) (ht : 0 ≤ t) : UnitField P where
  val x := b.val (N x.2) (t,x.1)
  meas := by
    have h := (b.series_meas N).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd :
      Measurable fun u : Space 2 × Ω => ((t,u.1),u.2))
    exact h.ennreal_toReal
  nn _ := ENNReal.toReal_nonneg
  int x := (b.real_mean hN (t,x) ht).1
  mean x := (b.real_mean hN (t,x) ht).2

attribute [local irreducible] Profile.full

def fullUnit (hal : α < 2) (ht : 0 ≤ t) : UnitField P where
  val x := Profile.flat.full N α β (t,x.1) x.2
  meas := (Profile.flat.full_meas (N:=N) (α:=α) (β:=β)).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd :
    Measurable fun u : Space 2 × Ω => ((t,u.1),u.2))
  nn _ := Profile.flat.full_nonneg _ _
  int x := Profile.flat.full_int (q:=(t,x)) hN ha hb ht
  mean x := by
    rw [Profile.flat.full_mean (q:=(t,x)) hN ha hal hb ht]
    exact ENNReal.toReal_one

variable {h : Space 2 → ℝ}

lemma Response.obs_ae (b : Response α) (ht : 0 ≤ t)
    (hm : Measurable h) (hi : Integrable h) (hn : ∀ x, 0 ≤ h x) :
    (fun ω => (b.obs (fun x => ENNReal.ofReal (h x)) t (N ω)).toReal) =ᵐ[P]
      (b.unit hN ht).test h := by
  let J := fun x => ENNReal.ofReal (h x)
  have hJ : Measurable J := hm.ennreal_ofReal
  have hf : (∫⁻ x, J x) ≠ ∞ := by
    unfold J
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [b.obs_finite hN ht hJ hf] with ω hω
  let F := fun x => J x * b.series (N ω) (t,x)
  have hF : Measurable F := (b.joint N hJ t).comp (measurable_const.prodMk measurable_id :
    Measurable fun x : Space 2 => (ω,x))
  change (∫⁻ x, F x).toReal = ∫ x, h x * b.val (N ω) (t,x)
  rw [← integral_toReal hF.aemeasurable (ae_lt_top hF hω.ne)]
  simp only [F,J,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hn _),val]

omit [IsProbabilityMeasure P] in
theorem mix_ae {X Y : Ω → ℝ} (hm : Mix P X) (he : X =ᵐ[P] Y) : Mix P Y := by
  have h (u : ℝ) : CDF P Y u = CDF P X u := by
    unfold CDF
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [he] with ω hω
    simp [hω]
  simpa only [Mix,h] using hm

theorem full_mix (hal : α < 2) (ht : 0 ≤ t)
    (hm : Measurable h) (hi : Integrable h) (hn : ∀ x, 0 ≤ h x) :
    Mix P ((fullUnit hN ha hb hal ht).test h) := by
  let X := fullUnit hN ha hb hal ht
  let Y := fun n => (smooth ha hb n).unit hN ht
  have he : TendstoInMeasure P (fun n => (Y n).test h) atTop (X.test h) :=
    X.averaging h hm hi (fun x => smooth_point hN ha hb hal (t,x) ht)
  apply mix_of_inMeasure (X.tested h hm hi).1.aemeasurable _ he
  intro n
  have hf : (∫⁻ x, ENNReal.ofReal (h x)) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact ENNReal.ofReal_ne_top
  exact mix_ae (soft_mix hN ha hb (level_pos zero_lt_one n) ht hm.ennreal_ofReal hf)
    ((smooth ha hb n).obs_ae hN ht hm hi hn)

include hN ha hb in
/-- The scaled centered test is integrable and centered. Positivity is needed
only for the last assertion about its distribution function. -/
theorem properties (hal : α < 2) (ht : 0 ≤ t) (hm : Measurable h) (hi : Integrable h)
    {a : ℝ} (hpos : 0 < a) :
    let Y := fun ω => (∫ x, h x * (Profile.flat.full N α β (t,x) ω - 1)) / a
    Integrable Y P ∧ (∫ ω, Y ω ∂P) = 0 ∧ ((∀ x, 0 ≤ h x) → LogCDF P Y) := by
  let X := fullUnit hN ha hb hal ht
  let Y := fun ω => (∫ x, h x * (Profile.flat.full N α β (t,x) ω - 1)) / a
  have he : (fun ω => (X.test h ω - ∫ x, h x)/a) =ᵐ[P] Y := by
    filter_upwards [(X.prod_integrable h hm hi).prod_left_ae] with ω hω
    simp only [UnitField.test,Y,mul_sub,mul_one]
    rw [← integral_sub hω hi]
    rfl
  obtain ⟨hint,hmean⟩ := X.tested h hm hi
  refine ⟨((hint.sub (integrable_const _)).div_const a).congr he,?_,?_⟩
  · rw [← integral_congr_ae he,integral_div,integral_sub hint (integrable_const _),
      hmean,integral_const,probReal_univ,one_smul,sub_self,zero_div]
  · intro hn
    exact (mix_ae ((full_mix hN ha hb hal ht hm hi hn).affine (∫ x, h x) hpos) he).logCDF

include hN ha in
theorem logCDF (hal : α < 2) (hβ : 0 < β) (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) :
    LogCDF P (D.fluctuation N α β) :=
  (properties hN ha hβ.le hal D.ht.le D.measurable D.integrable
    (fluctScale_pos ha hal hβ)).2.2 hn

include hN ha in
/-- Small-ball estimate for a nonnegative spatial test of the fully
compensated, untruncated solution, for each fixed stable index. -/
theorem small_ball (hal : α < 2) (hβ : 0 < β) (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x)
    (hr : 0 < r) (hm : r < (∫ ω, |D.fluctuation N α β ω| ∂P)/2) :
    P.real {ω | |D.fluctuation N α β ω| ≤ r} ≤
      2*r / ((∫ ω, |D.fluctuation N α β ω| ∂P)/2 - r) := by
  obtain ⟨hi, h0, hlog⟩ := properties hN ha hβ.le hal D.ht.le D.measurable D.integrable
    (fluctScale_pos ha hal hβ)
  exact Concentration.small_ball hi h0 (hlog hn) hr hm

end NonlinearEW.Cells
