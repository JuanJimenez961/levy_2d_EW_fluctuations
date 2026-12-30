import NonlinearEW.PositiveMomentTrunc

/-!
# A fourth moment inequality for a parameterized family of integrals

The right side has two terms. In the first both the parameter and
integration coordinates are inside the square. In the second the
integration coordinate is held fixed. Iteration therefore produces one
term for each subset of fixed visits.
-/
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

attribute [local irreducible] compInt
theorem pair_fatou {X : Ω → A → ℝ≥0∞} {Xn : ℕ → Ω → A → ℝ≥0∞}
    {r : ℝ≥0∞} (hm : Measurable (uncurry X)) (hn : ∀ n, Measurable (uncurry (Xn n)))
    (ht : ∀ ω a, X ω a ≠ ∞)
    (hd : ∀ᵐ a ∂ν, ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω a) atTop (𝓝 (X ω a)))
    (hb : ∀ n, (∫⁻ ω, (∫⁻ a, Xn n ω a ∂ν)^2 ∂P) ≤ r) :
    (∫⁻ ω, (∫⁻ a, X ω a ∂ν)^2 ∂P) ≤ r := by
  have hg (n : ℕ) : Measurable (pair P (Xn n) (Xn n)) := pair_meas (hn n) (hn n)
  have he (n : ℕ) :
      (∫⁻ a, pair P (Xn n) (Xn n) a ∂ν.prod ν) =
        ∫⁻ ω, (∫⁻ a, Xn n ω a ∂ν)^2 ∂P := by
    rw [pair_sum (hn n) (hn n)]
    simp only [sq]
  rw [show (∫⁻ ω, (∫⁻ a, X ω a ∂ν)^2 ∂P) = ∫⁻ a, pair P X X a ∂ν.prod ν by
    rw [pair_sum hm hm]; simp only [sq]]
  refine le_trans ?_ ((lintegral_liminf_le (μ := ν.prod ν) (u := atTop) hg).trans
    (liminf_le_of_le (by isBoundedDefault) ?_))
  · refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_snd.ae hd] with a ha hb
    have hG (n : ℕ) : Measurable fun ω => Xn n ω a.1 * Xn n ω a.2 :=
      ((hn n).comp (measurable_id.prodMk (measurable_const (a := a.1)))).mul
        ((hn n).comp (measurable_id.prodMk (measurable_const (a := a.2))))
    refine le_trans ?_ (lintegral_liminf_le (μ := P) (u := atTop) hG)
    refine lintegral_mono_ae ?_
    filter_upwards [ha,hb] with ω h₁ h₂
    exact (ENNReal.Tendsto.mul h₁ (.inr (ht ω a.2)) h₂ (.inr (ht ω a.1))).liminf_eq.ge
  · intro b hbb
    obtain ⟨n,hn'⟩ := hbb.exists
    exact hn'.trans ((he n).le.trans (hb n))

theorem fourth (hN : SatisfiesMecke N P (intensity d α)) (ν : Measure A) [SigmaFinite ν]
    (h : Joint L) (hp : ∀ a, IsPredictableFun (L a))
    (hd : ∀ᵐ a ∂ν, PredictableDomain N P (intensity d α) (L a)) :
    (∫⁻ ω, (∫⁻ a, out α L N ω a ∂ν)^2 ∂P) ≤
    80 * ((∫⁻ ω, (∫⁻ a, row α L N ω a ∂ν)^2 ∂P) +
      (∫⁻ v, (∫⁻ a, cell L N v a ∂ν)^2 ∂P.prod (intensity d α))) := by
  let X := out α L N
  let Xn (n : ℕ) := out α (trim ν α L n) N
  have hm : Measurable (uncurry X) := h.out_meas α N
  have hn (n : ℕ) : Measurable (uncurry (Xn n)) := (trim_joint h ν α n).out_meas α N
  refine pair_fatou hm hn (fun _ _ => ENNReal.pow_ne_top eNorm_ne_top) ?_ (trim_fourth hN ν h hp)
  filter_upwards [hd] with a ha
  filter_upwards [trim_tendsto ν h hN ha] with ω h₁
  have ht := (h₁.pow 2).eNorm
  simp only [eNorm_pow] at ht
  exact ht

theorem scalar_fourth (hN : SatisfiesMecke N P (intensity d α))
    (h : PredictableDomain N P (intensity d α) F) :
    (∫⁻ ω, ‖compInt F (intensity d α) (N ω)‖ₑ ^ 4 ∂P) ≤ 80 *
      ((∫⁻ ω, (∫⁻ z, ‖F z (N ω)‖ₑ ^ 2 ∂intensity d α)^2 ∂P) +
       (∫⁻ z, ∫⁻ ω, ‖F z (N ω)‖ₑ ^ 4 ∂P ∂intensity d α)) := by
  have he := fourth hN (Measure.dirac ()) (L := fun _ => F)
    (h.meas.comp measurable_snd) (fun _ => h.pred) (ae_of_all _ fun _ => h)
  have hm : Measurable (fun v : Ω × Jump d => ‖F v.2 (N v.1)‖ₑ ^ 4) :=
    ((measurable_comp_kernel h.meas).comp measurable_swap).eNorm.pow_const _
  simp only [out,row,size,cell,lintegral_dirac,← pow_mul,show (2:ℕ)*2=4 by decide] at he
  rw [lintegral_prod_symm _ hm.aemeasurable] at he
  exact he

theorem deterministic_fourth (hN : SatisfiesMecke N P (intensity d α))
    (ν : Measure A) [SigmaFinite ν] {f : A → Jump d → ℝ} (hm : Measurable (uncurry f))
    (hd : ∀ᵐ a ∂ν, Ordered.Domain (intensity d α) (f a)) :
    (∫⁻ ω, (∫⁻ a, ‖compInt (fun z _ => f a z) (intensity d α) (N ω)‖ₑ ^ 2 ∂ν)^2 ∂P) ≤
      80 * ((∫⁻ a, ∫⁻ z, ‖f a z‖ₑ ^ 2 ∂intensity d α ∂ν)^2 +
        ∫⁻ z, (∫⁻ a, ‖f a z‖ₑ ^ 2 ∂ν)^2 ∂intensity d α) := by
  let H : A → Input d := fun a z _ => f a z
  have h : Joint H := hm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hi : ∀ᵐ a ∂ν, PredictableDomain N P (intensity d α) (H a) := by
    filter_upwards [hd] with a ha
    refine ⟨h.section_meas a,fun _ _ _ _ => rfl,?_,?_⟩
    · simpa only [H,lintegral_const,measure_univ,mul_one] using ha.first
    · simpa only [H,lintegral_const,measure_univ,mul_one] using ha.second
  have he := fourth hN ν (L := H) h (fun _ _ _ _ _ => rfl) hi
  have hv : Measurable (fun v : Ω × Jump d => (∫⁻ a, ‖f a v.2‖ₑ ^ 2 ∂ν)^2) :=
    (((hm.eNorm.pow_const (2:ℕ)).lintegral_prod_left' (μ := ν)).comp measurable_snd).pow_const _
  simp only [out,row,size,cell,H] at he
  rw [lintegral_prod_symm _ hv.aemeasurable] at he
  simp only [lintegral_const,measure_univ,mul_one] at he
  exact he

end NonlinearEW.Positive.Moment
