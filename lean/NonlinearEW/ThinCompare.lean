import NonlinearEW.ThinKernel

/-! Conditional averaging of the independent noise component. The
deterministic compensation has to be split with the same intensity. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Thinning
open NonlinearEW.White
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a c : ℝ}

variable {E : Type*} [MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {M : Kernel E Profile.Z} [IsSFiniteKernel M] {q : SpaceTime 2}

lemma extra_mass (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) :
    (∫⁻ z, weightTop β a z ∂(ENNReal.ofReal (1-c^α) • levyMeasure α)) =
      ENNReal.ofReal ((1-c^α) * massTop α β a) := by
  have hu := Real.rpow_le_one hc.le hc' (zero_le_one.trans hα.le)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_weightTop hα hβ ha,
    ENNReal.ofReal_mul (sub_nonneg.mpr hu)]

lemma projection (N : Kernel Ω Profile.Z) [IsSFiniteKernel N] (hα : 1 < α) (hβ : 0 ≤ β)
    (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) (hM : SatisfiesMecke M Q (part α (1-c^α)))
    (hq : 0 ≤ q.1) (ω : Ω) :
    (∫⁻ v, Profile.flat.top α β a (pairNoise N M hc (ω,v)) q ∂Q) =
      Profile.flat.top α (β*c) (a/c) (N ω) q := by
  have hu := Real.rpow_le_one hc.le hc' (zero_le_one.trans hα.le)
  have hm := mul_nonneg (sub_nonneg.mpr hu) (massTop_nonneg hα hβ ha)
  have h := lintegral_sol_add heat (weightTop β a) 0 Profile.flat.val
    (ν:=ENNReal.ofReal (1-c^α) • levyMeasure α) hM isTransitionDensity_heat
    (measurable_weightTop β a) Profile.flat.heatFlow ((N ω).map (scalePoint hc))
    (c^α * massTop α β a) hm (extra_mass hα hβ ha hc hc') q hq
  rw [scaled_top hα hβ ha hc,show c^α * massTop α β a + (1-c^α) * massTop α β a =
    massTop α β a by ring] at h
  simp only [pairNoise,add_apply,Kernel.comap_apply,Kernel.map_apply _ (scalePoint hc).measurable]
  exact h

omit [IsSFiniteKernel N] [IsSFiniteKernel M] in
lemma cutoff_law (hN : SatisfiesMecke N P (intensity 2 α))
    (hM : SatisfiesMecke M Q (intensity 2 α)) (β a : ℝ) (q : SpaceTime 2) :
    P.map (Profile.flat.topAt N α β a q) = Q.map (Profile.flat.topAt M α β a q) := by
  let f (m : Measure Profile.Z) := (Profile.flat.top α β a (finitize (intensity 2 α) m) q).toReal
  have hf : Measurable f :=
    (Profile.flat.top_at (N:=finitize (intensity 2 α)) (α:=α) (β:=β) (a:=a) q).ennreal_toReal
  refine Eq.trans (Measure.map_congr ?_) ((map_comp_eq_of_satisfiesMecke hN hM hf).trans
    (Measure.map_congr ?_))
  · filter_upwards [ae_finitize_eq hN] with ω h using by simp only [f,Profile.topAt,h]
  filter_upwards [ae_finitize_eq hM] with ω h using by simp only [f,Profile.topAt,h]

def truncated (N : Kernel Ω Profile.Z) (α β a : ℝ) (q : SpaceTime 2) (ω : Ω) :=
  min (Profile.flat.topAt N α β a q ω) 1

lemma truncated_int (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Kernel Ω Profile.Z) [IsSFiniteKernel N] (α β a : ℝ) (q : SpaceTime 2) :
    Integrable (truncated N α β a q) P := by
  refine (integrable_const (1:ℝ)).mono'
    ((Profile.flat.top_at (N:=N) (α:=α) (β:=β) (a:=a) q).ennreal_toReal.min
      measurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,truncated,Profile.topAt,abs_of_nonneg (le_min ENNReal.toReal_nonneg zero_le_one)]
  exact min_le_right _ _

lemma cutoff_eq (hN : SatisfiesMecke N P (intensity 2 α)) (hM : SatisfiesMecke M Q (intensity 2 α))
    (β a : ℝ) (q : SpaceTime 2) :
    ∫ ω, truncated N α β a q ω ∂P = ∫ v, truncated M α β a q v ∂Q := by
  have hm : Measurable (fun x : ℝ => min x 1) := measurable_id.min measurable_const
  have he := congrArg (fun μ => ∫ x : ℝ, min x 1 ∂μ) (cutoff_law hN hM β a q)
  have h₁ : Measurable (Profile.flat.topAt N α β a q) := (Profile.flat.top_at _).ennreal_toReal
  have h₂ : Measurable (Profile.flat.topAt M α β a q) := (Profile.flat.top_at _).ennreal_toReal
  rw [integral_map h₁.aemeasurable hm.aestronglyMeasurable,
    integral_map h₂.aemeasurable hm.aestronglyMeasurable] at he
  exact he

lemma cutoff_mono (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) (hq : 0 ≤ q.1) :
    (∫ ω, truncated N α β a q ω ∂P) ≤ ∫ ω, truncated N α (β*c) (a/c) q ω ∂P := by
  obtain ⟨E,mE,Q,M,hQ,hK,hM⟩ := exists_satisfiesMecke (part α (1-c^α))
  let K := pairNoise N M hc
  have hP := paired hN (zero_le_one.trans hα.le) hc hc' hM
  have hi := truncated_int (P.prod Q) K α β a q
  rw [cutoff_eq hN hP,integral_prod _ hi]
  refine integral_mono_ae hi.integral_prod_left (truncated_int P N α (β*c) (a/c) q) ?_
  filter_upwards [top_finite Profile.flat hN hα (mul_nonneg hβ hc.le) (div_pos ha hc) q hq,
    hi.prod_right_ae] with ω hf hω
  let F (v : E) := Profile.flat.top α β a (K (ω,v)) q
  have hu : Measurable F := (Profile.flat.top_at (N:=K) (α:=α) (β:=β) (a:=a) q).comp
    (measurable_const.prodMk measurable_id)
  have hev : ∫⁻ v, F v ∂Q = Profile.flat.top α (β*c) (a/c) (N ω) q :=
    projection N hα hβ ha hc hc' hM hq ω
  have hfin := hev.trans_ne hf.ne
  have he := integral_toReal hu.aemeasurable (ae_lt_top hu hfin)
  rw [hev] at he
  refine le_min ?_ ?_
  · exact (integral_mono hω (integrable_toReal_of_lintegral_ne_top hu.aemeasurable hfin)
      (fun v => min_le_left _ _)).trans_eq he
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hω (integrable_const (1:ℝ)) (fun v => min_le_right _ _)

end NonlinearEW.Thinning
