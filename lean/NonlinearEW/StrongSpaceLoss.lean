import NonlinearEW.StrongSpaceDistance
import NonlinearEW.SobolevField

/-!
# An exponentially small error in localized spatial power norm
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β b L κ G ρ t T M r e : ℝ}

open NonlinearEW.Ordered NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat masked maskedSpatial evolve
variable {v : ℝ} {φ : Cutoff Space2}

lemma pointBound_pos (hG : 0 < G) (hT : 0 < T) (ρ α v e : ℝ) :
    0 < pointBound G ρ T α v e := by
  have hf := firstConstant_pos hG hT
  have hu := uniformMoment_pos G ρ T
  have hp := Positive.pointConstant_pos G ρ hT
  unfold pointBound expBound powerSize expError
  change 0 < ENNReal.ofReal (((1 * firstConstant G T + 2 *
    (uniformMoment G ρ T * 1^e + (1+(1^2*(Positive.pointConstant G ρ T*G) + 1^2)))) ^
      (1/v)) * Real.exp _)
  positivity

def lossMoment (P : Measure Ω) (φ : Cutoff Space2)
    (N : Kernel Ω (Atom (Space 2))) (α β b L t v : ℝ) (x : Space2) :=
  ∫⁻ ω, ‖spatial φ (loss N α β b L t ω) x‖ₑ ^ v ∂P

omit [IsProbabilityMeasure P] in
lemma lossMoment_eq (hv : 0 ≤ v) (x : Space2) :
    lossMoment P φ N α β b L t v x =
      ‖φ.val x‖ₑ^v * ∫⁻ ω, ‖loss N α β b L t ω x.ofLp‖ₑ ^ v ∂P := by
  unfold lossMoment
  simp_rw [enorm_spatial,ENNReal.mul_rpow_of_nonneg _ _ hv]
  exact lintegral_const_mul _ ((loss_at _ _ _ _ _ _).eNorm.pow_const _)

lemma loss_mass_limit (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hv : 1 < v) (hv' : v < e) (φ : Cutoff Space2) :
    ∃ A, A ≤ windowMass φ v * pointBound G ρ T α v e ^ v ∧
      Tendsto (fun b => Planar.mass P φ (loss N α β b L t) v) (𝓝[>] 0) (𝓝 A) := by
  let w (x : Space2) := ‖φ.val x‖ₑ^v
  let F (x : Space2) := w x * eLpNorm (Profile.flat.full N α β (t,x.ofLp) -
    H.point hN Profile.flat x.ofLp) (ENNReal.ofReal v) P ^ v
  let R := (pointBound G ρ T α v e + varianceBound α β L κ T)^v
  have hw : Measurable w := φ.smooth.continuous.measurable.eNorm.pow_const _
  have h₀ := (zero_lt_one.trans hv).le
  refine ⟨∫⁻ x, F x,?_,?_⟩
  · rw [windowMass,←lintegral_mul_const _ hw]
    exact lintegral_mono fun x => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (H.point_exp hN hv hv' Profile.flat x.ofLp) h₀)
  · have hm (b) := (measurable_spatial φ (loss_meas (N:=N) α β b L t)).eNorm.pow_const v
    have he (b) : Planar.mass P φ (loss N α β b L t) v =
        ∫⁻ x, lossMoment P φ N α β b L t v x :=
      lintegral_lintegral_swap (hm b).aemeasurable
    simp_rw [he]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => w x * R)
    · exact Eventually.of_forall fun b => (hm b).lintegral_prod_left'
    · filter_upwards [Ioc_mem_nhdsGT (cap_pos H)] with b hb
      refine ae_of_all _ fun x => ?_
      rw [lossMoment_eq h₀]
      exact mul_le_mul' le_rfl (loss_moment hN H hv hv' hb.1 hb.2 _)
    · rw [lintegral_mul_const _ hw]
      exact ENNReal.mul_ne_top (windowMass_lt_top φ (zero_lt_one.trans hv)).ne
        (ENNReal.rpow_ne_top_of_nonneg h₀ (ENNReal.add_ne_top.mpr
          ⟨pointBound_finite G ρ T α v e,varianceBound_finite α β L κ T⟩))
    · refine ae_of_all _ fun x => ?_
      simp_rw [lossMoment_eq h₀]
      exact (ENNReal.continuous_const_mul (ENNReal.rpow_ne_top_of_nonneg h₀
        (show ‖φ.val x‖ₑ ≠ ∞ from eNorm_ne_top))).continuousAt.tendsto.comp (loss_limit hN H hv hv' x.ofLp)



theorem loss_mass (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hv : 1 < v) (hv' : v < e) (φ : Cutoff Space2) :
    ∃ b, 0 < b ∧ b ≤ L ∧ Planar.mass P φ (loss N α β b L t) v ≤
      (windowMass φ v + 1) * pointBound G ρ T α v e ^ v := by
  obtain ⟨A,hA,ht⟩ := loss_mass_limit hN H hv hv' φ
  have h₀ := zero_lt_one.trans hv
  have hw := windowMass_lt_top φ h₀
  have he := pointBound_pos H.power.size H.power.horizon ρ α v e
  have hs := ENNReal.rpow_ne_top_of_nonneg h₀.le (pointBound_finite G ρ T α v e)
  have hlt : A < (windowMass φ v + 1) * pointBound G ρ T α v e ^ v :=
    hA.trans_lt (ENNReal.mul_lt_mul_left (ENNReal.rpow_pos_of_nonneg he h₀.le).ne' hs
      (by simpa using ENNReal.add_lt_add_left hw.ne zero_lt_one))
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioc 0 L from
    Ioc_mem_nhdsGT (cap_pos H)).and
    (ht.eventually (gt_mem_nhds hlt))).exists
  exact ⟨b,hb.1,hb.2,hb'.le⟩

def lossConstant (hr : Range v r) (φ : Cutoff Space2) :=
  (ENNReal.ofReal (hr.constant^v) * (windowMass φ v + 1)) ^ (1/v)

lemma lossConstant_finite (hr : Range v r) (φ : Cutoff Space2) : lossConstant hr φ ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.pos.le)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨(windowMass_lt_top φ hr.pos).ne,ENNReal.one_ne_top⟩))

theorem loss_version (hN : SatisfiesMecke N P (intensity 2 α))
    (H : ExpData α β L t T κ G ρ e) (hr : Range v r) (hv' : v < e) (φ : Cutoff Space2) :
    ∃ b, 0 < b ∧ b ≤ L ∧ ∃ X : Ω → H^{-r}(Space2),
      Version P φ (loss N α β b L t) X ∧
      (∫⁻ ω, ‖X ω‖ₑ ∂P) ≤ lossConstant hr φ * pointBound G ρ T α v e := by
  obtain ⟨b,hb,hL,hm⟩ := loss_mass hN H hr.lo hv' φ
  have hf := hm.trans_lt (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
    ⟨(windowMass_lt_top φ hr.pos).ne,ENNReal.one_ne_top⟩)
    (ENNReal.rpow_ne_top_of_nonneg hr.pos.le (pointBound_finite G ρ T α v e))).lt_top
  obtain ⟨X,hX⟩ := hr.version_of_mass (loss_meas α β b L t) hf
  refine ⟨b,hb,hL,X,hX,(hX.l1 hr (loss_meas ..) hf).trans ?_⟩
  have hp := one_div_nonneg.mpr hr.pos.le
  refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hm) hp).trans_eq ?_
  rw [←mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ hp,←ENNReal.rpow_mul,
    mul_one_div_cancel hr.pos.ne',ENNReal.rpow_one]
  rfl


end NonlinearEW.StrongSpace
