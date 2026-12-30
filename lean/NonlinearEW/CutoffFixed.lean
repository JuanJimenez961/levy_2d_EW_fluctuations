import NonlinearEW.CutoffContinuity

/-!
# The finite-band and zero-lower-cutoff fixed points

The series already solves the compensated equation at a positive endpoint.
Passing to zero uses the uniform field estimate and continuity of the
operator. The resulting stochastic integral has U_L itself as input.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff
open StablePAM.CompensatedCompletion
variable {r : ℝ}

def initial (m : Profile) : Input := fun q _ => m.real q

def solution (m : Profile) (α β b L : ℝ) : Input :=
  if b = 0 then limitField m α β L else field m α β b L

lemma solution_pos (m : Profile) (hb : 0 < b) :
    solution m α β b L = field m α β b L := ite_eq_right hb.ne'

lemma solution_zero (m : Profile) : solution m α β 0 L = limitField m α β L := ite_eq_left rfl

lemma causal_initial (m : Profile) : Causal (initial m) :=
  ⟨m.real_meas.comp measurable_fst, fun _ _ _ _ => rfl⟩

lemma causal_solution (m : Profile) : Causal (solution m α β b L) := by
  unfold solution
  split
  · exact causal_limitField m
  · exact causal_field m

omit [IsSFiniteKernel N] in
lemma sample_field (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α)) (q : SpaceTime 2) :
    sample N (field m α β b L) q =ᵐ[P] m.bandAt N α β b L q := by
  filter_upwards [ae_finitize_eq hN] with ω hw
  simp only [sample,field,profileVersion,hw,Profile.bandAt]

omit [IsSFiniteKernel N] in
lemma sample_limit (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α)) (q : SpaceTime 2) :
    sample N (limitField m α β L) q =ᵐ[P] m.bandLimit N α β L q :=
  (limitField_eq m hN).mono fun _ hw => hw q

omit [IsSFiniteKernel N] in
lemma weighted_initial (m : Profile) (hp : 0 < p) (hr : 0 ≤ r) :
    weighted N P p r T (initial m) ≤ ENNReal.ofReal m.size := by
  refine iSup_le fun q => ?_
  change factor (-r) q.val.1 * eLpNorm (fun _ : Ω => m.real q.val) (ENNReal.ofReal p) P ≤ _
  rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    measure_univ,ENNReal.one_rpow,mul_one,Real.eNorm_eq_ofReal
      (show 0 ≤ m.real q.val from ENNReal.toReal_nonneg)]
  exact (mul_le_of_le_one_left' (factor_le_one hr q.property.1.le)).trans
    (ENNReal.ofReal_le_ofReal (m.real_le q.val q.property.1.le))

theorem solution_finite (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (T : ℝ) :
    weighted N P p r T (solution m α β b L) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=bound m α β L p T))
    ((weighted_le hr).trans (iSup_le fun q => ?_))
  have hq := q.property.1.le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (bound_mono m hα hβ hL.le hp hp2 q.property.2))
  rcases hb.eq_or_lt with rfl|h
  · rw [solution_zero,eLpNorm_congr_ae (sample_limit m hN q.val)]
    exact m.bandLimit_bound hN hα hβ hL hp hp2 q.val hq
  · rw [solution_pos m h,eLpNorm_congr_ae (sample_field m hN q.val)]
    exact m.bandAt_bound hN hα hβ h hbL hp hp2 q.val hq

theorem solution_limit (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (T : ℝ) :
    Tendsto (fun b => weighted N P p r T (field m α β b L - limitField m α β L))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (m.band_uniform hN hα hβ hL hp hp2 T) (fun _ => zero_le) ?_
  intro b
  refine (weighted_le hr).trans_eq ?_
  unfold slabNorm
  refine iSup_congr fun q => eLpNorm_congr_ae ?_
  exact (sample_field m hN q.val).sub (sample_limit m hN q.val)

lemma field_fixed (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    let U := field m α β b L
    sample N U q =ᵐ[P] sample N (initial m + K α β b L U) q := by
  dsimp only
  rw [K_pos hb]
  have h := ae_compInt_profile hN (measurable_weight β b L) m.heatFlow
    (mass_nonneg hα hβ hb hbL) (lintegral_weight hα hβ hb hbL) q hq (m.finite q hq)
  filter_upwards [h,ae_finitize_eq hN] with ω he hn
  simp only [sample,Pi.add_apply,rawK,field,hn,he,initial,Profile.real]
  rw [profileVersion,hn]
  ring

private lemma limit_residual (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T) :
    let U := limitField m α β L
    weighted N P p (tilt α β L p) T (U - (initial m + K α β 0 L U)) = 0 := by
  let U := limitField m α β L
  let V := fun b => field m α β b L
  let J := fun b => K α β b L
  let W := weighted N P p (tilt α β L p) T
  have hr := (tilt_pos hα hβ hL.le hp hp2).le
  have hU : Causal U := causal_limitField m
  have hu : W U ≠ ∞ := by
    simpa only [solution_zero] using
      solution_finite m hN hα hβ hL (le_refl 0) hL.le hp hp2 hr T
  have hd := solution_limit m hN hα hβ hL hp hp2 hr T
  have he := K_limit hN hα hβ hL hp hp2 hr hT hU hu
  have h := hd.add ((ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (1/2)) hd
    (Or.inr ENNReal.ofReal_ne_top)).add he)
  rw [mul_zero,zero_add,zero_add] at h
  refine le_antisymm (ge_of_tendsto h ?_) zero_le
  filter_upwards [Ioc_mem_nhdsGT hL] with b hb
  have hv : W (V b) ≠ ∞ := by
    simpa only [solution_pos m hb.1] using
      solution_finite m hN hα hβ hL hb.1.le hb.2 hp hp2 hr T
  have hk := K_sub_half hN hα hβ hL hb.1.le hb.2 hp hp2 hT (causal_field m) hv hU hu
  have hx : W (U - (initial m + J 0 U)) =
      W ((U - V b) + (J b (V b) - J 0 U)) := by
    apply weighted_congr
    intro q hq _
    filter_upwards [field_fixed m hN hα hβ hb.1 hb.2 q hq.le] with ω hw
    change V b q (N ω) = initial m q (N ω) + J b (V b) q (N ω) at hw
    simp only [sample,Pi.add_apply,Pi.sub_apply,hw]
    ring
  change W (U - (initial m + J 0 U)) ≤ W (V b - U) +
    (ENNReal.ofReal (1/2) * W (V b - U) + W (J 0 U - J b U))
  rw [hx]
  refine (weighted_add (hα.trans hp)).trans (add_le_add weighted_comm.le ?_)
  exact (weighted_triangle (hα.trans hp) _ (J b U) _).trans (add_le_add hk weighted_comm.le)

/-- At either a finite or a zero lower cutoff, the series solution is
a fixed point of precisely the convolution defined on configurations. -/
theorem solution_fixed (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h2 : α < 2) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (q : SpaceTime 2) (hq : 0 < q.1) :
    let U := solution m α β b L
    sample N U q =ᵐ[P] sample N (initial m + K α β b L U) q := by
  rcases hb.eq_or_lt with rfl|h
  · rw [solution_zero]
    have he := limit_residual m hN hα hβ hL (p:=(α+2)/2) (by linarith) (by linarith) hq.le
    exact ae_of_weighted_zero (by linarith) he q hq le_rfl
  · rw [solution_pos m h]
    exact field_fixed m hN hα hβ h hbL q hq.le

/-- U_L minus its free heat evolution equals the completed compensated
integral of the heat link times the predictable U_L. -/
theorem bandLimit_mild (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hp : α < p) (hp2 : p < 2)
    (q : SpaceTime 2) (hq : 0 < q.1) :
    IsCompensatedLpIntegral N P (intensity 2 α) p
      (fieldLink (weight β 0 L) 0 q (limitField m α β L))
      (fun ω => m.bandLimit N α β L q ω - m.real q) := by
  have hu := solution_finite m hN hα hβ hL (le_refl 0) hL.le hp hp2 (le_refl 0) q.1
  have he := solution_fixed m hN hα (hp.trans hp2) hβ hL (le_refl 0) hL.le q hq
  simp only [solution_zero] at hu he
  have hJ := K_integral hN hα hβ hL (le_refl 0) hL.le hp hp2 (le_refl 0) hq.le
    (causal_limitField m) hu q hq le_rfl
  have hx : sample N (K α β 0 L (limitField m α β L)) q =ᵐ[P]
      fun ω => m.bandLimit N α β L q ω - m.real q := by
    filter_upwards [he,sample_limit (β:=β) (L:=L) m hN q] with ω he hw
    rw [← hw,he]
    exact (add_sub_cancel_left _ _).symm
  refine ⟨hJ.memLp.ae_eq hx,hJ.converges.congr fun _ => ?_⟩
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hx)

end Cutoff
end NonlinearEW.White
