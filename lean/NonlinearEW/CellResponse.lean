import NonlinearEW.CellChainLimit

/-!
# Finite first-moment jump responses

Each mark z contributes b(z) and the compensator uses the same response.
For nonnegative responses, order gives an L¹ comparison after centering.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells


structure Response (α : ℝ) where
  fn : ℝ → ℝ
  meas : Measurable fn
  nn : ∀ z, 0 ≤ fn z
  fin : Integrable fn (levyMeasure α)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}


namespace Response
variable (b : Response α)

def w (z : ℝ) := ENNReal.ofReal (b.fn z)
def drift := ∫ z, b.fn z ∂levyMeasure α
def series := sol heat b.w 0 (fun _ : Base => 1) b.drift
def val (m : Config) (q : Base) := (b.series m q).toReal

@[fun_prop] theorem wm : Measurable b.w := b.meas.ennreal_ofReal
theorem wf (z) : b.w z ≠ ∞ := ENNReal.ofReal_ne_top
theorem positive : 0 ≤ b.drift := integral_nonneg b.nn
theorem total : (∫⁻ z, b.w z ∂levyMeasure α) = ENNReal.ofReal b.drift :=
  (ofReal_integral_eq_lintegral_ofReal b.fin (ae_of_all _ b.nn)).symm

theorem series_meas (N : Kernel Ω Point) [IsSFiniteKernel N] :
    Measurable fun u : Base × Ω => b.series (N u.2) u.1 :=
  measurable_sol_kernel heat _ 0 _ measurable_heat b.wm measurable_const _ N

theorem mean (hN : SatisfiesMecke N P (intensity 2 α)) (q : Base) (hq : 0 ≤ q.1) :
    (∫⁻ ω, b.series (N ω) q ∂P) = 1 :=
  lintegral_sol heat _ _ _ hN isTransitionDensity_heat b.wm (isHarmonic_one 0)
    b.positive b.total q hq

theorem finite (hN : SatisfiesMecke N P (intensity 2 α)) (q : Base) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, b.series (N ω) q < ∞ :=
  ae_sol_lt_top heat _ 0 _ hN isTransitionDensity_heat b.wm (isHarmonic_one 0)
    b.positive b.total q hq ENNReal.one_ne_top

attribute [local irreducible] series
theorem real_mean (hN : SatisfiesMecke N P (intensity 2 α)) (q : Base) (hq : 0 ≤ q.1) :
    Integrable (fun ω => b.val (N ω) q) P ∧ (∫ ω, b.val (N ω) q ∂P) = 1 := by
  have hg := (b.series_meas N).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  have hm : Measurable (fun ω => b.series (N ω) q) := hg
  have hf : (∫⁻ ω, b.series (N ω) q ∂P) ≠ ∞ := by
    rw [b.mean hN q hq]; exact ENNReal.one_ne_top
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    (integral_toReal hm.aemeasurable (b.finite hN q hq)).trans (by
      rw [b.mean hN q hq, ENNReal.toReal_one])⟩

theorem comparison (a : Response α) (hN : SatisfiesMecke N P (intensity 2 α))
    (hab : a.fn ≤ b.fn) (q : Base) (hq : 0 ≤ q.1) :
    (∫ ω, |b.val (N ω) q - a.val (N ω) q| ∂P) ≤ 2*q.1*(b.drift-a.drift) := by
  obtain ⟨ha,ea⟩ := a.real_mean hN q hq
  obtain ⟨hb,eb⟩ := b.real_mean hN q hq
  have hd : a.drift ≤ b.drift := integral_mono a.fin b.fin hab
  let z := Real.exp (-((b.drift-a.drift)*q.1))
  have he : z ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hd) hq))
  have hu : (∫ ω, |b.val (N ω) q - a.val (N ω) q| ∂P) ≤
      ∫ ω, (b.val (N ω) q - a.val (N ω) q) + (2*(1-z))*a.val (N ω) q ∂P := by
    refine integral_mono_ae (hb.sub ha).abs ((hb.sub ha).add (ha.const_mul _)) ?_
    filter_upwards [b.finite hN q hq] with ω hω
    have hw : a.w ≤ b.w := fun t => ENNReal.ofReal_le_ofReal (hab t)
    unfold series at hω
    have hk := ENNReal.toReal_mono hω.ne
      (sol_ge heat 0 (fun _ => 1) hw a.drift b.drift (N ω) q)
    rw [sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hk
    have ht : z * a.val (N ω) q ≤ b.val (N ω) q := by unfold val series; exact hk
    clear hk
    have h0 : 0 ≤ a.val (N ω) q := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith,by nlinarith⟩
  have hh : Integrable (fun ω => b.val (N ω) q - a.val (N ω) q) P := hb.sub ha
  rw [integral_add hh (ha.const_mul (2*(1-z))),integral_sub hb ha,
    integral_const_mul,eb,ea] at hu
  unfold z at hu
  linarith [Real.add_one_le_exp (-((b.drift-a.drift)*q.1))]

end Response

def softened (ha : 1 < α) (hb : 0 ≤ β) (hd : 0 < δ) : Response α :=
  ⟨soft α β δ,soft_meas _ _ _,soft_nn hb _ _,soft_integrable ha hb hd⟩

end NonlinearEW.Cells
