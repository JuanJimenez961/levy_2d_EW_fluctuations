import NonlinearEW.RawLimit

/-!
# Equality of the two definitions of the stable integral

An absolute first moment is only required after each *raw* lower cutoff.
No expected α moment is used. The passage from almost sure to finite
expected characteristic takes place on the stopping levels of the basis.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete] {α : ℝ}
  {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity d α))
  (ha : 1 < α) (hb : α < 2)
  {H : Field d Ω} {l : ℕ → ℝ}

theorem big_integral (hH : (basis hN ha hb).Predictable H) (ω : Ω) :
    (∫⁻ a, ‖big H ω a‖ₑ ∂(basis hN ha hb).intensity) =
      ∫⁻ y, ‖(basis hN ha hb).drift (H (y,ω))‖ₑ ∂base d := by
  let _ := (basis hN ha hb).sigmaFinite
  rw [Noise.intensity,lintegral_prod _ ((big_pred hH).path ω).eNorm.aemeasurable]
  apply lintegral_congr
  intro y
  rw [drift_mass,← large_mass ha]
  rfl

theorem big_finite (hH : (basis hN ha hb).Predictable H)
    (hf : (∫⁻ ω, ∫⁻ y, (basis hN ha hb).characteristic (H (y,ω)) ∂base d ∂P) ≠ ∞) :
    finite (basis hN ha hb) (big H) := by
  refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => ?_)
  rw [big_integral hN ha hb hH]
  exact lintegral_mono fun _ => le_self_add

theorem big_center (hH : (basis hN ha hb).Predictable H)
    (hf : finite (basis hN ha hb) (big H)) :
    (basis hN ha hb).centered (big H) =ᵐ[P] (basis hN ha hb).largeDrift H := by
  filter_upwards [(big_pred hH).integrable_path hf] with ω hi
  change Integrable (big H ω) ((base d).prod (levyMeasure α)) at hi
  change (∫ v, big H ω v ∂(basis hN ha hb).N ω) -
      (∫ a, big H ω a ∂(base d).prod (levyMeasure α)) =
    (∫ y, (basis hN ha hb).drift (H (y,ω)) ∂base d) +
      ∫ v, big H ω v ∂(basis hN ha hb).N ω
  rw [integral_prod _ hi]
  simp_rw [drift_large hN ha hb]
  rw [integral_neg,add_comm,sub_eq_add_neg]
  rfl

omit [IsProbabilityMeasure P] [P.IsComplete] in
theorem restrict_limit {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (ht : TendstoInMeasure P Y atTop Z) (E : Set Ω) :
    TendstoInMeasure (P.restrict E) Y atTop Z := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht ε hε)
    (fun _ => zero_le) (fun _ => Measure.restrict_le_self _)

theorem raw_tendsto (hH : (basis hN ha hb).Predictable H)
    (hf : ∀ n, finite (basis hN ha hb) (raw (jump H) (l n)))
    (hl : Tendsto l atTop (𝓝 0)) {Y : Ω → ℝ}
    (hY : (basis hN ha hb).IsIntegral H Y) :
    TendstoInMeasure P (fun n => (basis hN ha hb).centered (raw (jump H) (l n)))
      atTop Y := by
  let ξ := basis hN ha hb
  have hz : ∀ᵐ z ∂ξ.ν, 0 < z := positive_marks α
  have hy := (Noise.integral_iff_canonical hH).mp hY
  apply patch_limit_given (Noise.levelEvent_meas hH) (Noise.levelEvent_cover hy.1)
  intro m
  let U := ξ.stop H m
  have hU : ξ.Predictable U := hH.beforeLevel hH hy.1 m
  have hA : finite ξ (big U) :=
    big_finite hN ha hb hU (Noise.finite_stopped_characteristic hH m)
  have hB (n) : finite ξ (raw (jump U) (l n)) := by
    refine smaller (hf n) ?_
    intro ω v
    unfold raw jump
    split
    · dsimp only [U,Noise.stop]
      by_cases hx : (v.1,ω) ∈ beforeLevel (ξ.characteristic ∘ H) m <;> simp [hx]
    · exact le_rfl
  have hC (n) : finite ξ (raw (ξ.small H m) (l n)) := by
    refine smaller (hB n) ?_
    intro ω v
    unfold raw
    split
    · change ‖χ (jump U ω v)‖ₑ ≤ ‖jump U ω v‖ₑ
      unfold χ; split <;> simp
    · exact le_rfl
  obtain ⟨Z,hZ,hY'⟩ := hy.2 m
  have ha' := first_gap (big_pred hU) hA hz hl
  have hb' := square_gap (Noise.small_predictable hH hy.1 m)
    (Noise.small_finite hH hy.1 m) hz hl hC hZ
  have ht := restrict_limit (StablePAM.tendstoInMeasure_add ha' hb') (ξ.levelEvent H m)
  refine ht.congr (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem (Noise.levelEvent_meas hH m),
      ae_restrict_of_ae (raw_decomp hU (l n) (hB n))] with ω he hd
    have hr : raw (jump H) (l n) ω = raw (jump U) (l n) ω := by
      funext v
      unfold raw jump
      rw [show H (v.1,ω) = U (v.1,ω) from Noise.stopped_eq_of_mass_lt
        (ξ:=ξ) (H:=H) (n:=m) he v.1]
    exact hd.symm.trans (by unfold Noise.centered; rw [hr])
  · filter_upwards [ae_restrict_mem (Noise.levelEvent_meas hH m),
      ae_restrict_of_ae (big_center hN ha hb hU hA),hY'] with ω he hd hZ'
    have hu (y : LevyIntegration.ST d) : H (y,ω) = U (y,ω) :=
      Noise.stopped_eq_of_mass_lt (ξ:=ξ) (H:=H) (n:=m) he y
    rw [hZ',Pi.add_apply,hd]
    congr 1
    unfold Noise.largeDrift jump
    simp_rw [hu]

/-- Identify any raw-cutoff limit with the Daniell integral, up to
almost sure equality. In particular this applies to the predictable
convolution supplied by the PAM construction. -/
theorem raw_isIntegral (hH : (basis hN ha hb).Predictable H)
    (hen : ∀ᵐ ω ∂P, energy α H ω ≠ ∞)
    (hf : ∀ n, finite (basis hN ha hb) (raw (jump H) (l n)))
    (hl : Tendsto l atTop (𝓝 0)) {Y : Ω → ℝ}
    (ht : TendstoInMeasure P
      (fun n => (basis hN ha hb).centered (raw (jump H) (l n))) atTop Y) :
    (basis hN ha hb).IsIntegral H Y := by
  obtain ⟨J,hJ⟩ := Noise.integral_exists hH ((admissible_iff hN ha hb H).mpr hen)
  have he := tendstoInMeasure_ae_unique (raw_tendsto hN ha hb hH hf hl hJ) ht
  exact ⟨hJ.1,hJ.2.congr (fun _ => EventuallyEq.rfl) he⟩

end NonlinearEW.Transport
