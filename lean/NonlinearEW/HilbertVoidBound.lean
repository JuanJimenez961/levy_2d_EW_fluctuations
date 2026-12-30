import NonlinearEW.HilbertVoid

/-!
# Uniform first moments of Hilbert-valued lower truncations on void events

Only the small marks in the final convolution need a moment above α.
On the void event these are estimated with a spatial envelope, while
the other final marks are estimated without localization in first mean.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
open NonlinearEW.White
namespace Input

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}
  {w : ℝ → ℝ≥0∞} {u : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}
  (F : Input 2 H)
  {γ L A : ℝ}

def weightedEnergy (p A : ℝ) :=
  ∫⁻ q, ‖F.val q‖ₑ ^ p * spatialEnvelope 0 A q

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma weighted_last_energy {Q : Measure Ω} [IsFiniteMeasure Q] (hw : Measurable w)
    (hp : 0 < p)
    (hb : ∀ q, 0 ≤ q.1 → q.1 ≤ T →
      (∫⁻ ω, ‖pre α β a q (N ω)‖ₑ^p ∂Q) ≤ spatialEnvelope 0 A q) :
    (∫⁻ ω, ∫⁻ z, ‖(F.lastJump α β a T hw).val z (N ω)‖ₑ^p ∂intensity 2 α ∂Q) ≤
      (∫⁻ z, w z^p ∂levyMeasure α) * F.weightedEnergy p A := by
  have hj := ((F.lastJump α β a T hw).sample_meas (N:=N)).eNorm.pow_const p
  have hK : Measurable (fun q => ‖F.val q‖ₑ^p * spatialEnvelope 0 A q) :=
    (F.meas.eNorm.pow_const p).mul (by unfold spatialEnvelope; fun_prop)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine le_trans ?_ ((lintegral_intensity (ν:=levyMeasure α) (lam:=volume)
    (fun z => w z^p) 0 (hw.pow_const p) hK T).trans_le ?_)
  · refine lintegral_mono fun z => ?_
    have hsec : Measurable (fun ω => ‖pre α β a (z.1,z.2.1) (N ω)‖ₑ ^ p) :=
      ((pre_meas α β a).comp (measurable_const.prodMk N.measurable)).eNorm.pow_const p
    by_cases ht : 0 < z.1 ∧ z.1 < T
    · simp only [lastJump,multiply,ite_eq_left ht,eNorm_smul,eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        mul_right_comm _ (‖pre _ _ _ _ _‖ₑ ^ p) (‖F.val _‖ₑ ^ p),
        lintegral_const_mul _ hsec,← mul_assoc]
      exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow
        (by rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)
        hp.le) le_rfl) (hb (z.1,z.2.1) ht.1.le ht.2.le)
    · simp [lastJump,multiply,ht,ENNReal.zero_rpow_of_pos hp]
  · refine mul_le_mul_right ?_ _
    apply (setLIntegral_le_lintegral _ _).trans
    rw [← lintegral_prod _ hK.aemeasurable]
    exact le_rfl

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma last_zero (α β a T : ℝ) (hγ : 0 ≤ γ) (hL : 1 ≤ L)
    (z : Profile.Z) (hz : z ∈ truncSet T 0 γ L) (n : Env) :
    (F.lastJump α β a T (measurable_weight β a 1)).val z n = 0 := by
  have h₁ : 1 ≤ (1 + ‖z.2.1 - 0‖)^γ :=
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hγ
  have hh : z.2.2 ∉ Ioc a 1 := fun h => not_le.mpr
    ((one_le_mul_of_one_le_of_one_le hL h₁).trans_lt hz.2) h.2
  simp [lastJump,multiply,weight,indicator_of_notMem hh]

lemma void_small_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (ha₁ : a ≤ 1) (hp : α < p) (hp₂ : p < 2)
    (hγ : 0 ≤ γ) (hL : 1 ≤ L)
    (hb : ∀ q : SpaceTime 2, 0 ≤ q.1 → q.1 ≤ T →
      (∫⁻ ω, voidInd (truncSet T 0 γ L) (N ω) * cutoffSolTop α β a (N ω) q ^ p ∂P) ≤
        spatialEnvelope 0 A q) :
    (∫⁻ ω in voidEvent N (truncSet T 0 γ L),
      ‖F.last N α β a T (measurable_weight β a 1) ω‖ₑ^p ∂P) ≤
      4 * (ENNReal.ofReal (α * β^p * (1:ℝ)^(p-α) / (p-α)) * F.weightedEnergy p A) := by
  have hR := measurableSet_truncSet T (0:Space 2) γ L
  have hw := measurable_weight β a 1
  have hp₀ := zero_lt_one.trans (hα.trans hp)
  have hi := F.last_int hN hα hβ ha T hw
    ((lintegral_weight hα hβ ha ha₁).trans_ne ENNReal.ofReal_ne_top)
  refine ((F.lastJump α β a T hw).void_moment hN hR
    (F.last_zero _ _ _ _ hγ hL) hi (hα.trans hp) hp₂).trans ?_
  refine mul_le_mul_right ((F.weighted_last_energy hw hp₀ ?_).trans
    (mul_le_mul_left (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha.le hp) _)) _
  intro q hq hq'
  rw [lintegral_voidEvent hR]
  refine (lintegral_mono_ae ?_).trans (hb q hq hq')
  filter_upwards [pre_ae hN β a] with ω hω
  rw [hω,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp₀.le) _

lemma void_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (hp : α < p) (hp₂ : p < 2) (hγ : 0 ≤ γ) (hL : 1 ≤ L)
    (hg : γ*(p-α) < 1-(2:ℝ)*(p-1)/2) (T : ℝ)
    (hF : ∀ A, 0 ≤ A → F.weightedEnergy p A < ∞) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ a, 0 < a → a ≤ 1 →
      (∫⁻ ω in voidEvent N (truncSet T 0 γ L),
        ‖F.last N α β a T (measurable_weightTop β a) ω‖ₑ ∂P) ≤ B := by
  obtain ⟨A,hA,hb,_⟩ := exists_void_cutoffSolTop_moment hN hα hβ hp hp₂ hγ
    (zero_le_one.trans hL) (by simpa using hg) T (0:Space 2)
  let S := voidEvent N (truncSet T 0 γ L)
  let Q := P.restrict S
  let C := 4 * (ENNReal.ofReal (α * β^p * (1:ℝ)^(p-α) / (p-α)) * F.weightedEnergy p A)
  let D := 2 * (ENNReal.ofReal (massTop α β 1) * ENNReal.ofReal F.energy)
  have hp₁ := hα.trans hp
  have hd : 0 < 1/p := one_div_pos.mpr (zero_lt_one.trans hp₁)
  have hd' : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp₁)).mpr hp₁)
  have hC : C < ∞ := by
    unfold C
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hF A (zero_le_one.trans hA)))
  refine ⟨C^(1/p)*Q univ^(1-1/p) + D, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hd.le hC.ne)
    (ENNReal.rpow_lt_top_of_nonneg hd'.le (measure_ne_top Q univ)),by unfold D; finiteness⟩,?_⟩
  intro a ha ha₁
  have hm := F.last_meas (N:=N) α β a T (measurable_weight β a 1)
  have hs := lintegral_rpow_le_rpow_lintegral_mul (μ:=Q) hm.eNorm zero_lt_one hp₁
  simp only [ENNReal.rpow_one] at hs
  have hs' := hs.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
    (F.void_small_power hN hα hβ ha ha₁ hp hp₂ hγ hL (hb ha)) hd.le) _)
  have hh := F.last_bound hN hα hβ ha T (measurable_weightTop β 1)
  rw [lintegral_weightTop hα hβ zero_lt_one] at hh
  refine le_trans ?_ (add_le_add hs' ((setLIntegral_le_lintegral S _).trans hh))
  rw [← lintegral_add_left hm.eNorm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (F.last_split hN hα hβ ha T ha₁)] with ω hω
  rw [hω,Pi.add_apply]
  exact eNorm_add_le _ _

end Input
end NonlinearEW.Hilbert
