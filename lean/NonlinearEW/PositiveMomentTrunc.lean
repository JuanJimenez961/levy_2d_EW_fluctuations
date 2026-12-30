import NonlinearEW.PositiveFourthBound

/-! # Localizing predictable families before passing to a fourth moment -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [SigmaFinite ν]
    {L : A → Input d}

open scoped Classical

def trim (ν : Measure A) [SigmaFinite ν] (α : ℝ) (L : A → Input d) (n : ℕ)
    (a : A) (z : Jump d) (m : Env d) : ℝ :=
  if a ∈ spanningSets ν n ∧ z ∈ spanningSets (intensity d α) n ∧ |L a z m| ≤ n
    then L a z m else 0

theorem trim_joint (h : Joint L) (ν : Measure A) [SigmaFinite ν] (α : ℝ) (n : ℕ) :
    Joint (trim ν α L n) :=
  Measurable.ite (((measurableSet_spanningSets ν n).preimage measurable_fst).inter
    (((measurableSet_spanningSets (intensity d α) n).preimage measurable_snd.fst).inter
      (measurableSet_le (continuous_abs.measurable.comp h) (measurable_const (a := (n:ℝ)))))) h
      (measurable_const (a := (0:ℝ)))

theorem trim_bound (h : Joint L) (hp : ∀ a, IsPredictableFun (L a))
    (ν : Measure A) [SigmaFinite ν] (α : ℝ) (n : ℕ) (a : A) :
    BoundedField α (spanningSets (intensity d α) n) n (trim ν α L n a) := by
  refine ⟨(trim_joint h _ _ _).section_meas a,?_,measurableSet_spanningSets _ _,
    (measure_spanningSets_lt_top _ _).ne,?_,?_⟩
  · intro z w m hz
    unfold trim
    rw [hp a z w m hz]
  · intro z hz m
    simp [trim,hz]
  · intro z m
    unfold trim
    split
    next h => exact h.2.2
    simp

theorem trim_le (ν : Measure A) [SigmaFinite ν] (α : ℝ) (L : A → Input d) (n : ℕ)
    (a : A) (z : Jump d) (m : Env d) : ‖trim ν α L n a z m‖ₑ ≤ ‖L a z m‖ₑ := by
  unfold trim
  split <;> simp

theorem trim_eq (ν : Measure A) [SigmaFinite ν] (α : ℝ) (L : A → Input d)
    (a : A) (z : Jump d) (m : Env d) :
    ∀ᶠ n in atTop, trim ν α L n a z m = L a z m := by
  obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets ν) a
  obtain ⟨j,hj⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets (intensity d α)) z
  obtain ⟨k,hk⟩ := exists_nat_ge |L a z m|
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j,eventually_ge_atTop k]
    with n hn hn' hn''
  exact ite_eq_left (And.intro (monotone_spanningSets ν hn hi)
    ⟨monotone_spanningSets _ hn' hj,hk.trans (Nat.cast_le.mpr hn'')⟩)

theorem trim_tendsto (ν : Measure A) [SigmaFinite ν] (h : Joint L)
    (hN : SatisfiesMecke N P (intensity d α)) {a : A}
    (ha : PredictableDomain N P (intensity d α) (L a)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => compInt (trim ν α L n a) (intensity d α) (N ω))
      atTop (𝓝 (compInt (L a) (intensity d α) (N ω))) := by
  filter_upwards [paths hN ha] with ω hi
  have he (μ : Env d) (hμ : Integrable (fun z => L a z (N ω)) μ) :
      Tendsto (fun n => ∫ z, trim ν α L n a z (N ω) ∂μ)
        atTop (𝓝 (∫ z, L a z (N ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖L a z (N ω)‖) ?_ hμ.norm ?_ ?_
    · exact fun n => (((trim_joint h ν α n).section_meas a).comp
        (measurable_id.prodMk (measurable_const (a := N ω)))).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun z => by unfold trim; split <;> simp
    · exact ae_of_all _ fun z => tendsto_const_nhds.congr'
        ((trim_eq ν α L a z (N ω)).mono (fun _ h => h.symm))
  exact (he _ hi.1).sub (he _ hi.2)

theorem trim_fourth (hN : SatisfiesMecke N P (intensity d α)) (ν : Measure A) [SigmaFinite ν]
    (h : Joint L) (hp : ∀ a, IsPredictableFun (L a)) (n : ℕ) :
    (∫⁻ ω, (∫⁻ a, out α (trim ν α L n) N ω a ∂ν)^2 ∂P) ≤
    80 * ((∫⁻ ω, (∫⁻ a, row α L N ω a ∂ν)^2 ∂P) +
      (∫⁻ v, (∫⁻ a, cell L N v a ∂ν)^2 ∂P.prod (intensity d α))) := by
  let U := spanningSets ν n
  let S := spanningSets (intensity d α) n
  have hB := budget_finite (measure_spanningSets_lt_top (intensity d α) n).ne (n:ℝ)
  have he (ω : Ω) : (∫⁻ a, row α (trim ν α L n) N ω a ∂ν) ≤ budget α S n * ν U := by
    rw [← lintegral_indicator_const (measurableSet_spanningSets ν n)]
    refine lintegral_mono fun a => ?_
    by_cases ha : a ∈ spanningSets ν n
    · rw [indicator_of_mem ha]
      exact (trim_bound h hp ν α n a).size_bound _
    simp [row,size,trim,ha]
  refine (bounded_fourth hN ν (trim_joint h ν α n) (trim_bound h hp ν α n)
    (ENNReal.mul_ne_top hB (measure_spanningSets_lt_top ν n).ne) he).trans ?_
  refine mul_le_mul' le_rfl (add_le_add
    (lintegral_mono fun ω => pow_le_pow_left' (lintegral_mono fun a => ?_) _)
    (lintegral_mono fun v => pow_le_pow_left' (lintegral_mono fun a => ?_) _))
  · exact lintegral_mono fun z => pow_le_pow_left' (trim_le ν α L n a z (N ω)) _
  · exact pow_le_pow_left' (trim_le ν α L n a v.2 (N v.1)) _

end NonlinearEW.Positive.Moment
