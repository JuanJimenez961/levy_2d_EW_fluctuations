import NonlinearEW.HilbertPicard

/-!
# Excess moments above the weak-coupling mark cutoff

For a finite lower cutoff a, split the marks at cutHeight β. The bound
depends on the lower cutoff only through its admissibility. In particular,
the term from the small marks is exactly their moment, with coefficient one.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sobolev.High
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}

def smallMoment (α β p : ℝ) := α * β^p * (cutHeight β)^(p-α) / (p-α)

def largeMoment (α β e : ℝ) := α * β^e * (cutHeight β)^(e-α) / (α-e)

lemma small_nn (hα : 1 < α) (hβ : 0 ≤ β) (hp : α < p) : 0 ≤ smallMoment α β p := by
  unfold smallMoment
  positivity [height_pos β,zero_lt_one.trans hα,sub_pos.mpr hp]

lemma large_nn (hα : 1 < α) (hβ : 0 ≤ β) (he : e < α) : 0 ≤ largeMoment α β e := by
  unfold largeMoment
  positivity [height_pos β,zero_lt_one.trans hα,sub_pos.mpr he]

lemma small_cap (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hp : α < p) :
    (∫⁻ z in Ioc a (cutHeight β), weightAll β z ^ p ∂levyMeasure α) ≤
      ENNReal.ofReal (smallMoment α β p) := by
  have hb := lintegral_weight_rpow_le (b := cutHeight β) (zero_lt_one.trans hα).le hβ
    ha.le hp
  refine le_trans (b := ∫⁻ z in Ioc a (cutHeight β),
    weight β a (cutHeight β) z ^ p ∂levyMeasure α) ?_ ((setLIntegral_le_lintegral _ _).trans hb)
  apply setLIntegral_mono' measurableSet_Ioc
  intro z hz
  exact le_of_eq (by simp [weight,weightAll,indicator_of_mem hz])

lemma large_exact (hα : 1 < α) (hβ : 0 ≤ β) (he : 0 < e) (heα : e < α) :
    (∫⁻ z in Ioi (cutHeight β), weightAll β z ^ e ∂levyMeasure α) =
      ENNReal.ofReal (largeMoment α β e) := by
  have hh := lintegral_weightTop_rpow_band_zero (a := fun _ => cutHeight β)
    (zero_lt_one.trans hα).le hβ (fun _ => height_pos β) he heα
  refine Eq.trans ?_ hh
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro z hz
  simp only [weightTop,weightAll,indicator_of_mem
    (show z ∈ Ioi (0 : ℝ) from (height_pos β).trans hz)]

lemma band_restrict (α β a : ℝ) (m : Measure Profile.Z) (q : SpaceTime 2) :
    sol heat (weightAll β) 0 (fun _ => 1) (mass α β a (cutHeight β))
      (m.restrict (markSet (Ioc a (cutHeight β)))) q = Profile.flat.band α β a m q := by
  rw [← sol_indicator heat (weightAll β) 0 (fun _ => 1) measurableSet_Ioc]
  rfl

lemma band_pow (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ cutHeight β)
    (hp : α < p) (hp2 : p < 2) (he : 0 < e) (hep : e < p)
    (hc : cost α β p T ≤ 1/4) (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    (∫⁻ ω, Profile.flat.band α β a (N ω) q ^ e ∂P) ≤ 4 := by
  have hm := (Profile.flat.band_meas (α:=α) (β:=β) (a:=a) (N:=N)).comp
    (show Measurable (fun ω : Ω => (q,ω)) by fun_prop)
  simp only [Function.comp_def] at hm
  have h := lintegral_rpow_le_rpow_lintegral_mul (μ := P) hm he hep
  rw [measure_univ,ENNReal.one_rpow,mul_one] at h
  have hi : (∫⁻ ω, Profile.flat.band α β a (N ω) q ^ p ∂P) ≤ 2^p :=
    (le_iSup_of_le (f := fun z : {q : SpaceTime 2 // q.1 ∈ Icc 0 T} =>
      ∫⁻ ω, Profile.flat.band α β a (N ω) z.val ^ p ∂P)
      ⟨q,hq,ht⟩ le_rfl).trans (Flat.band_peak hN hα hβ ha hb hp hp2 hc)
  apply (h.trans (ENNReal.rpow_le_rpow hi (div_pos he (he.trans hep)).le)).trans
  rw [← ENNReal.rpow_mul,mul_div_cancel₀ _ (he.trans hep).ne']
  apply (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (hep.trans hp2).le).trans_eq
  norm_num
/-- Extra cost of retaining the high marks in a pointwise moment of order e. -/
theorem top_excess (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ cutHeight β)
    (hp : α < p) (hp2 : p < 2) (he : 1 < e) (heα : e < α)
    (hc : cost α β p T ≤ 1/4)
    (hs : 8 * smallMoment α β p * Real.Gamma (2-p) ≤ 1)
    (hl : largeMoment α β e * budget e T ≤ 4)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    (∫⁻ ω, Profile.flat.top α β a (N ω) q ^ e ∂P) ≤
      (∫⁻ ω, Profile.flat.band α β a (N ω) q ^ e ∂P) +
      ENNReal.ofReal (largeMoment α β e * budget e T) := by
  have he₀ := zero_lt_one.trans he
  have hA : MeasurableSet (markSet (X := Space 2) (Ioc a (cutHeight β))) :=
    measurableSet_markSet measurableSet_Ioc
  have hM := satisfiesMecke_restrict hN hA
  rw [intensity_restrict_markSet] at hM
  have hlow : (∫⁻ z in Ioc a (cutHeight β), weightAll β z ∂levyMeasure α) =
      ENNReal.ofReal (mass α β a (cutHeight β)) :=
    (lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_weight hα hβ ha hb)
  have hhigh : (∫⁻ z in Ioi (cutHeight β), weightAll β z ∂levyMeasure α) =
      ENNReal.ofReal (massTop α β (cutHeight β)) :=
    (lintegral_indicator measurableSet_Ioi _).symm.trans
      (lintegral_weightTop hα hβ (height_pos _))
  have hi := lintegral_sol_restrict_add_rpow_le heat (weightAll β) 0 (fun _ => 1) hA
    (measurableSet_Ioi (a := cutHeight β)) (fun _ h h' => not_lt.mpr h.2 h')
    (meckeOn_of_satisfiesMecke hN _) isTransitionDensity_heat (measurable_weightAll β)
    (isHarmonic_one 0) (mass α β a (cutHeight β)) (massTop_nonneg hα hβ (height_pos _))
    hhigh (sub_pos.mpr he) (by linarith) q hq
  have heq (ω : Ω) : (N ω).restrict (markSet (Ioc a (cutHeight β))) +
      (N ω).restrict (markSet (Ioi (cutHeight β))) = (N ω).restrict (markSet (Ioi a)) := by
    rw [add_comm,restrict_markSet_Ioi_add hb]
  simp only [heq,mass_add_massTop,← cutoffSolTop_eq_restrict,show 1+(e-1)=e by ring,
    large_exact hα hβ he₀ heα] at hi
  have hl' : ENNReal.ofReal (largeMoment α β e) * ENNReal.ofReal (budget e T) ≤ 4 := by
    rw [← ENNReal.ofReal_mul (large_nn hα hβ heα)]
    exact (ENNReal.ofReal_le_ofReal hl).trans_eq (by norm_num)
  have hsmall (z : SpaceTime 2) (hz : 0 ≤ z.1) (ht' : z.1 ≤ T) :
      (∫⁻ ω, sol heat (weightAll β) 0 (fun _ => 1) (mass α β a (cutHeight β))
        ((N.restrict hA) ω) z ^ e ∂P) ≤ 4 := by
    simp only [Kernel.restrict_apply,band_restrict]
    exact band_pow hN hα hβ ha hb hp hp2 he₀ (heα.trans hp) hc z hz ht'
  have hu := iterate_sup_excess hM (measurable_weightAll β) (mass_nonneg hα hβ ha hb)
    hlow (hα.trans hp) hp2 (small_nn hα hβ hp) (small_cap hα hβ ha hp)
    hs he₀ (heα.trans hp) hsmall hl' q hq ht
  simp only [Kernel.restrict_apply,band_restrict,← ENNReal.ofReal_mul (large_nn hα hβ heα)] at hu
  exact hi.trans hu

end NonlinearEW.Sobolev.High
