import NonlinearEW.SobolevKernel

/-!
# Square-integrable Hilbert input for the planar heat convolution

The kernel is localized in its output variable. Its L² norm alone has
a nonintegrable pole in time. The Fourier split lowers this pole below
one for every strictly negative Sobolev order, however close to zero.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open NonlinearEW.Hilbert

namespace Planar

variable {t r C : ℝ} {φ : Cutoff Space2}

def profile (φ : Cutoff Space2) (t : ℝ) (z : SpaceTime 2) (x : Space2) :=
  if z.1 ∈ Ioo 0 t then slice φ (t-z.1) (toPlane z.2) x else 0

lemma profile_meas (φ : Cutoff Space2) (t : ℝ) : Measurable (uncurry (profile φ t)) := by
  have h := (slice_meas φ).comp (show Measurable (fun p : SpaceTime 2 × Space2 =>
    (t-p.1.1,toPlane p.1.2,p.2)) from
    (measurable_const.sub measurable_fst.fst).prodMk
      ((toPlane.measurable.comp measurable_fst.snd).prodMk measurable_snd))
  simp only [Function.comp_def] at h
  exact Measurable.ite (measurable_fst.fst measurableSet_Ioo) h measurable_const

lemma profile_int (φ : Cutoff Space2) (t : ℝ) (z : SpaceTime 2) : Integrable (profile φ t z) := by
  unfold profile
  by_cases h : z.1 ∈ Ioo 0 t
  · simpa only [ite_eq_left h] using slice_int φ (sub_pos.mpr h.2) (toPlane z.2)
  · simp only [ite_eq_right h]
    exact integrable_zero _ _ _

lemma profile_L2 (φ : Cutoff Space2) (t : ℝ) (z : SpaceTime 2) :
    MemLp (profile φ t z) 2 volume := by
  unfold profile
  by_cases h : z.1 ∈ Ioo 0 t
  · simpa only [ite_eq_left h] using slice_L2 φ (sub_pos.mpr h.2) (toPlane z.2)
  · simp only [ite_eq_right h]
    exact MemLp.zero

def heatObs (hr : 0 < r) (φ : Cutoff Space2) (t : ℝ) (z : SpaceTime 2) : H^{-r}(Space2) :=
  represent (profile_int φ t z) (weighted_memLp hr.le (profile_int φ t z) (profile_L2 φ t z))

lemma heat_meas (hr : 0 < r) (φ : Cutoff Space2) (t : ℝ) :
    Measurable (heatObs hr φ t) :=
  measurable_represent (profile_meas φ t) _ _

lemma test_heatObs (hr : 0 < r) (φ : Cutoff Space2) (t : ℝ) (z : SpaceTime 2)
    (ψ : 𝓢(Space2,ℂ)) :
    test (-r) ψ (heatObs hr φ t z) = ∫ x, ψ x • profile φ t z x :=
  represent_test _ _ _

lemma heatObs_zero (hr : 0 < r) (φ : Cutoff Space2) (t : ℝ) (z : SpaceTime 2)
    (hz : z.1 ∉ Ioo 0 t) : heatObs hr φ t z = 0 := by
  have h := represent_le_L2 hr.le (profile_int φ t z) (profile_L2 φ t z)
  change ‖heatObs hr φ t z‖^2 ≤ _ at h
  simp only [profile,ite_eq_right hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

def timePower (t a : ℝ) (s : ℝ) := if s ∈ Ioo 0 t then (t-s)^a else 0

lemma timePower_int (ht : 0 < t) {a : ℝ} (ha : -1 < a) : Integrable (timePower t a) := by
  have hi := ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr ha).integrable_indicator
    measurableSet_Ioo
  have he := ((Measure.measurePreserving_sub_left volume t).integrable_comp
    hi.aestronglyMeasurable).mpr hi
  refine he.congr (ae_of_all _ fun s => ?_)
  have hs : t-s ∈ Ioo 0 t ↔ s ∈ Ioo 0 t := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [Function.comp_apply,indicator,timePower,hs]

def control (t a T : ℝ) (z : SpaceTime 2) :=
  timePower t a z.1 * envelope T (toPlane z.2)

lemma control_int (ht : 0 < t) {a T : ℝ} (ha : -1 < a) (hT : 0 < T) :
    Integrable (control t a T) :=
  (timePower_int ht ha).mul_prod
    ((toPlane_volume.integrable_comp_emb toPlane.measurableEmbedding).mpr (envelope_int hT))

lemma heat_norm_le (hr : 0 < r) (h : Bounded φ t C) (z : SpaceTime 2) :
    ‖heatObs hr φ t z‖ ≤ C * control t (-1/2) (2*t) z := by
  by_cases hz : z.1 ∈ Ioo 0 t
  case neg => simp [heatObs_zero hr φ t z hz,control,timePower,hz]
  have hw := sub_pos.mpr hz.2
  have he : ‖heatObs hr φ t z‖^2 ≤ C^2 * (t-z.1)⁻¹ * envelope t (toPlane z.2) := by
    apply (represent_le_L2 hr.le (profile_int φ t z) (profile_L2 φ t z)).trans
    simp only [profile,ite_eq_left hz]
    exact slice_two_bound h hw (sub_le_self _ hz.1.le) _
  rw [control,timePower,ite_eq_left hz]
  have hC := h.1
  apply le_of_sq_le_sq _ (mul_nonneg hC (mul_nonneg (by positivity) (envelope_pos _ _).le))
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hw.le,show (-1/2:ℝ) * (↑(2:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one,← mul_assoc,envelope,← Real.exp_nat_mul]
  convert he using 3
  unfold envelope
  congr 1
  push_cast
  ring

lemma heat_int (hr : 0 < r) (φ : Cutoff Space2) (ht : 0 < t) :
    Integrable (heatObs hr φ t) := by
  obtain ⟨C,h⟩ := exists_bound φ t
  exact ((control_int ht (by norm_num : (-1:ℝ) < -1/2)
    (by positivity : 0 < 2*t)).const_mul C).mono' (heat_meas hr φ t).aestronglyMeasurable
      (ae_of_all _ (heat_norm_le hr h))
lemma heat_sq_le (hr : 0 < r) (h : Bounded φ t C) {q : ℝ} (hq : r ≤ q) (hd : 1 < q)
    (z : SpaceTime 2) :
    ‖heatObs hr φ t z‖^2 ≤
      (∫ v : Space2, (1+‖v‖^2)^(-q)) * C^2 * control t (r-q) t z +
      C^2 * control t (r-1) t z := by
  by_cases hz : z.1 ∈ Ioo 0 t
  case neg => simp [heatObs_zero hr φ t z hz,control,timePower,hz]
  have hw := sub_pos.mpr hz.2
  have ht : 0 < t := hz.1.trans hz.2
  have hd' : (Module.finrank ℝ Space2 : ℝ) < 2*q := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    push_cast
    linarith
  apply (represent_split hr.le (profile_int φ t z) (profile_L2 φ t z) hq hd' hw).trans
  simp only [control,timePower,profile,ite_eq_left hz]
  have hwt : t-z.1 ≤ t := sub_le_self _ hz.1.le
  have he := envelope_pos t (toPlane z.2)
  apply add_le_add
  · have hq' : 0 ≤ ∫ v : Space2, (1+‖v‖^2)^(-q) := integral_nonneg (fun v => by positivity)
    have h₁ := pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _))
      (slice_one_bound h hw hwt (toPlane z.2)) 2
    rw [mul_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (sq_le he.le (envelope_le ht (toPlane z.2)))
      (sq_nonneg C)
    apply (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity :
      0 ≤ (t-z.1)^(r-q) * (∫ v : Space2, (1+‖v‖^2)^(-q)))).trans_eq
    ring
  · apply (mul_le_mul_of_nonneg_left (slice_two_bound h hw hwt (toPlane z.2))
      (by positivity : 0 ≤ (t-z.1)^r)).trans_eq
    rw [Real.rpow_sub_one hw.ne']
    ring

theorem heat_sq (hr : 0 < r) (φ : Cutoff Space2) (ht : 0 < t) :
    Integrable (fun z => ‖heatObs hr φ t z‖^2) := by
  obtain ⟨C,h⟩ := exists_bound φ t
  let q := max r (1 + r/2)
  have hq : r ≤ q := le_max_left _ _
  have hd : 1 < q := lt_of_lt_of_le (by linarith : 1 < 1 + r/2) (le_max_right _ _)
  have hq' : -1 < r-q := by
    have : q < r+1 := max_lt (by linarith) (by linarith)
    linarith
  have h₁ := (control_int ht hq' ht).const_mul ((∫ v : Space2, (1+‖v‖^2)^(-q)) * C^2)
  have h₂ := (control_int ht (by linarith : -1 < r-1) ht).const_mul (C^2)
  refine (h₁.add h₂).mono' ((heat_meas hr φ t).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact heat_sq_le hr h hq hd z

/-- The localized heat response in H^{-r}(ℝ²), for r strictly positive. -/
def heatInput (hr : 0 < r) (φ : Cutoff Space2) (ht : 0 < t) : Input 2 H^{-r}(Space2) where
  val := heatObs hr φ t
  meas := heat_meas hr φ t
  int := heat_int hr φ ht
  sq := heat_sq hr φ ht

end Planar
end NonlinearEW.Sobolev
