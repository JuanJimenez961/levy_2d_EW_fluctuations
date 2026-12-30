import NonlinearEW.StrongSpaceProbe

/-!
# Lower-cutoff approximation in every required spatial power
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β b L κ G ρ t T M r e : ℝ}

open NonlinearEW.Positive NonlinearEW.Ordered NonlinearEW.White
attribute [local irreducible] StablePAM.heat masked maskedSpatial evolve

variable {p : ℝ≥0∞} {v : ℝ} {X Y : Ω → ℝ} {Z : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma moment_eq (hv : 0 < v) (hx : Measurable X) :
    (∫⁻ ω, ‖X ω‖ₑ ^ v ∂P) = eLpNorm X (ENNReal.ofReal v) P ^ v := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hv).ne'
    ENNReal.ofReal_ne_top hx.aestronglyMeasurable,ENNReal.toReal_ofReal hv.le,
    ← ENNReal.rpow_mul,div_mul_cancel₀ _ hv.ne',ENNReal.rpow_one]

lemma norm_triangle (hp : 1 ≤ p) (hp' : p ≤ 2) (X Y Z : Ω → ℝ) :
    eLpNorm (X-Z) p P ≤ eLpNorm (X-Y) p P + eLpNorm (Z-Y) 2 P := by
  rw [show X-Z = (X-Y)-(Z-Y) by abel]
  exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl (eLpNorm_le_eLpNorm_of_exponent_le hp'))

lemma norm_limit (hp : 1 ≤ p) (hp' : p ≤ 2) (X : Ω → ℝ)
    (h : Tendsto (fun b => eLpNorm (Z b-Y) 2 P) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun b => eLpNorm (X-Z b) p P) (𝓝[>] (0:ℝ)) (𝓝 (eLpNorm (X-Y) p P)) := by
  let A := eLpNorm (X-Y) p P
  have hu : Tendsto (fun b => A + eLpNorm (Z b-Y) 2 P) (𝓝[>] (0:ℝ)) (𝓝 A) := by
    simpa only [add_zero] using h.const_add A
  have hl : Tendsto (fun b => A - eLpNorm (Z b-Y) 2 P) (𝓝[>] (0:ℝ)) (𝓝 A) := by
    have he := (ENNReal.tendsto_sub (a:=A) (Or.inr ENNReal.zero_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds h)
    simpa only [tsub_zero,Function.comp_def] using he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ (fun b =>
    norm_triangle hp hp' X Y (Z b))
  intro b
  exact tsub_le_iff_right.mpr ((norm_triangle hp hp' X (Z b) Y).trans_eq
    (congrArg _ (eLpNorm_sub_comm _ _ _ _)))

def pointBound (G ρ T α v e : ℝ) :=
  expBound G ρ T α v e Profile.flat.size (Profile.flat.size^2 * (pointConstant G ρ T * G))

def varianceBound (α β L κ T : ℝ) :=
  ENNReal.ofReal (enlargedU (zParam κ (β*L) (2-α)) (T*(2-α)) - 1) ^ ((1:ℝ)/2)

lemma pointBound_finite (G ρ T α v e : ℝ) : pointBound G ρ T α v e ≠ ∞ :=
  ENNReal.ofReal_ne_top

lemma varianceBound_finite (α β L κ T : ℝ) : varianceBound α β L κ T ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

lemma cap_pos (H : ExpData α β L t T κ G ρ e) : 0 < L :=
  pos_of_mul_pos_right H.size H.coupling.le

lemma process_distance (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hb : 0 < b) (hL : b ≤ L) (x : Plane) :
    eLpNorm ((fun ω => process N α β b L t ω x) - H.point hN Profile.flat x) 2 P ≤
      varianceBound α β L κ T := by
  let F := maskedKernel (weight β 0 L) 0 Profile.flat.val (sieve α β L t) (t,x)
  let U := maskedKernel (weight β b L) 0 Profile.flat.val (sieve α β L t) (t,x)
  have hF : SecondSeries (intensity 2 α) t F := H.pointSeries Profile.flat x
  have hU : FirstSeries (intensity 2 α) t U :=
    (band_heatData Profile.flat.heatFlow Profile.flat.finite H.alpha H.coupling.le hb hL).masked_first
      (sieve_mask α β L t) (t,x) H.pos.le
  have hr : Retains F U := retains_point hb.le (t,x)
  have hU' := hr.second hF hU.meas
  have he : (fun ω => process N α β b L t ω x) =ᵐ[P] hU'.value hN := by
    unfold process masked
    exact (hU'.value_ae hN hU).symm
  change eLpNorm (_ - hF.value hN) 2 P ≤ _
  rw [eLpNorm_congr_ae (he.sub (EventuallyEq.refl _ _)),hU'.norm_distance hF hN hr.1.symm]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine (tsum_le_tsum (hr.error_le _ _)).trans ?_
  have h := point_kernel_sum (g:=Profile.flat.val) Profile.flat.heatFlow.measurable
    (G:=1) (fun _ _ => le_rfl) (zero_lt_one.trans H.alpha).le H.upper H.coupling
    le_rfl H.size H.pos H.horizon H.scale H.lambda.le H.inside H.denominator x
  rw [one_pow,one_mul] at h
  exact h



def loss (N : Kernel Ω (Atom Plane)) (α β b L t : ℝ) (ω : Ω) (x : Plane) :=
  Profile.flat.full N α β (t,x) ω - process N α β b L t ω x

lemma loss_meas (α β b L t : ℝ) : Measurable (uncurry (loss N α β b L t)) :=
  ((Profile.flat.full_meas (N:=N) (α:=α) (β:=β)).comp
    ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).sub
      (process_meas α β b L t)

lemma lower_norm (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (x : Plane) :
    Tendsto (fun b => eLpNorm ((fun ω => process N α β b L t ω x) -
      H.point hN Profile.flat x) 2 P) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  unfold process masked
  have ht := masked_limit hN Profile.flat.heatFlow Profile.flat.finite H.alpha H.coupling.le
    (cap_pos H) (sieve_mask α β L t) (t,x) H.pos.le (H.pointSeries Profile.flat x)
  unfold masked at ht
  exact ht

lemma loss_at (α β b L t : ℝ) (x : Plane) : Measurable (fun ω => loss N α β b L t ω x) := by
  have h := (loss_meas (N:=N) α β b L t).comp
    (show Measurable (fun ω : Ω => (ω,x)) by fun_prop)
  exact h

lemma loss_moment (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hv : 1 < v) (hv' : v < e)
    (hb : 0 < b) (hL : b ≤ L) (x : Plane) :
    (∫⁻ ω, ‖loss N α β b L t ω x‖ₑ ^ v ∂P) ≤
      (pointBound G ρ T α v e + varianceBound α β L κ T)^v := by
  have hh : Measurable (fun ω => loss N α β b L t ω x) :=
    loss_at α β b L t x
  rw [moment_eq (zero_lt_one.trans hv) hh]
  apply ENNReal.rpow_le_rpow _ (zero_lt_one.trans hv).le
  have h₂ : ENNReal.ofReal v ≤ 2 :=
    (ENNReal.ofReal_le_ofReal ((hv'.trans H.power.below).trans H.upper).le).trans_eq
      (ENNReal.ofReal_ofNat _)
  exact (norm_triangle (ENNReal.one_le_ofReal.mpr hv.le) h₂
    (Profile.flat.full N α β (t,x)) (H.point hN Profile.flat x)
    (fun ω => process N α β b L t ω x)).trans (add_le_add
      (H.point_exp hN hv hv' Profile.flat x) (process_distance hN H hb hL x))

lemma loss_limit (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hv : 1 < v) (hv' : v < e) (x : Plane) :
    Tendsto (fun b => ∫⁻ ω, ‖loss N α β b L t ω x‖ₑ ^ v ∂P) (𝓝[>] (0:ℝ))
      (𝓝 (eLpNorm (Profile.flat.full N α β (t,x) - H.point hN Profile.flat x)
        (ENNReal.ofReal v) P ^ v)) := by
  have h₂ : ENNReal.ofReal v ≤ 2 :=
    (ENNReal.ofReal_le_ofReal ((hv'.trans H.power.below).trans H.upper).le).trans_eq
      (ENNReal.ofReal_ofNat _)
  have ht := norm_limit (ENNReal.one_le_ofReal.mpr hv.le) h₂
    (Profile.flat.full N α β (t,x)) (lower_norm hN H x)
  refine ((ENNReal.continuous_rpow_const (y:=v)).continuousAt.tendsto.comp ht).congr ?_
  intro b
  exact (moment_eq (zero_lt_one.trans hv) (X:=fun ω => loss N α β b L t ω x)
    (loss_at α β b L t x)).symm


end NonlinearEW.StrongSpace
