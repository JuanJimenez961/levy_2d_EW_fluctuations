import NonlinearEW.HilbertMecke

/-!
# Deterministic Hilbert integrands and lower mark cut-offs

The amplitude has no boundedness hypothesis. We use an exact second moment
up to the mark at which the normalized jump size reaches one. The larger
marks need only their first moment.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α l b : ℝ}

/-- A representative of an element of L¹ ∩ L² on space-time. -/
structure Input (d : ℕ) (H : Type*) [NormedAddCommGroup H] [MeasurableSpace H] where
  val : SpaceTime d → H
  meas : Measurable val
  int : Integrable val
  sq : Integrable (fun q => ‖val q‖^2)

namespace Input

variable (F : Input d H)

/-- Mark amplitude with the paper's noise normalization. -/
def marked (α : ℝ) (I : Set ℝ) (z : Atom (Fin d → ℝ)) : H :=
  (noiseScale α * I.indicator id z.2.2) • F.val (z.1,z.2.1)

omit [CompleteSpace H] in
lemma marked_meas (α : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (F.marked α I) := by
  have h₁ : Measurable (fun z : Atom (Fin d → ℝ) => noiseScale α * I.indicator id z.2.2) :=
    (((measurable_id.indicator hI).comp (measurable_snd.comp measurable_snd))).const_mul _
  exact h₁.smul (F.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma marked_norm (α : ℝ) (I : Set ℝ) (z : Atom (Fin d → ℝ)) :
    ‖F.marked α I z‖ = Stein.product (fun q => ‖F.val q‖)
      (fun x => ‖noiseScale α * I.indicator id x‖) z := by
  rw [marked, norm_smul, mul_comm]
  rfl

omit [CompleteSpace H] in
lemma marked_int {I : Set ℝ} (hI : MeasurableSet I)
    (hi : Integrable (I.indicator id) (levyMeasure α)) :
    Integrable (F.marked α I) (intensity d α) := by
  rw [← integrable_norm_iff (F.marked_meas α hI).aestronglyMeasurable]
  simp_rw [marked_norm]
  exact (Stein.separated F.int.norm (hi.const_mul (noiseScale α)).norm).1

omit [CompleteSpace H] in
lemma marked_above_int (ha : 1 < α) (hl : 0 < l) :
    Integrable (F.marked α (Ioi l)) (intensity d α) :=
  F.marked_int measurableSet_Ioi (integrable_mark_above ha hl)

omit [CompleteSpace H] in
lemma marked_band_int (ha : 1 < α) (hl : 0 < l) (b : ℝ) :
    Integrable (F.marked α (Ioc l b)) (intensity d α) :=
  F.marked_int measurableSet_Ioc (integrable_mark_band ha hl)

/-- A compensated Bochner integral at a positive lower cut-off. -/
def cut (α : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ))) (l : ℝ) (ω : Ω) : H :=
  centered (F.marked α (Ioi l)) (intensity d α) (N ω)

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma cut_meas (α l : ℝ) : Measurable (F.cut α N l) :=
  measurable_centered (F.marked_meas α measurableSet_Ioi)

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma cut_int (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hl : 0 < l) :
    Integrable (F.cut α N l) P :=
  centered_integrable hN (F.marked_meas α measurableSet_Ioi) (F.marked_above_int ha hl)

omit [IsSFiniteKernel N] [CompleteSpace H] in
lemma cut_sub (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hl : 0 < l) (hlb : l ≤ b) :
    (F.cut α N l - F.cut α N b) =ᵐ[P] fun ω =>
      centered (F.marked α (Ioc l b)) (intensity d α) (N ω) := by
  have h₁ := F.marked_above_int ha hl
  have h₂ := F.marked_above_int ha (hl.trans_le hlb)
  have hsub : F.marked α (Ioi l) - F.marked α (Ioi b) = F.marked α (Ioc l b) := by
    funext z
    simp only [Pi.sub_apply, marked, ← sub_smul, ← mul_sub, indicator, mem_Ioi, mem_Ioc]
    split_ifs <;> simp_all <;> grind
  filter_upwards [sample_integrable hN (F.marked_meas α measurableSet_Ioi) h₁,
    sample_integrable hN (F.marked_meas α measurableSet_Ioi) h₂] with ω hw₁ hw₂
  simp only [Pi.sub_apply, cut, centered, ← hsub]
  rw [integral_sub hw₁ hw₂, integral_sub h₁ h₂]
  abel

omit [CompleteSpace H] in
lemma marked_band_sq (ha : 1 < α) (h₂ : α < 2) (hl : 0 < l) (hb : 0 < b) :
    Integrable (fun z => ‖F.marked α (Ioc l b) z‖^2) (intensity d α) ∧
    (∫ z, ‖F.marked α (Ioc l b) z‖^2 ∂intensity d α) ≤
      (∫ q, ‖F.val q‖^2) * ∫ z, Stein.low α b 2 z ∂levyMeasure α := by
  have hs := (Stein.low_moment (n := 2) ha h₂ hb (by simpa)).1
  obtain ⟨hi,he⟩ := Stein.separated F.sq hs
  have hm := ((F.marked_meas α (measurableSet_Ioc (a := l) (b := b))).norm.pow_const
    (2 : ℕ)).aestronglyMeasurable (μ := intensity d α)
  have hle (z : Atom (Fin d → ℝ)) : ‖F.marked α (Ioc l b) z‖^2 ≤
      Stein.product (fun q => ‖F.val q‖^2) (Stein.low α b 2) z := by
    by_cases h : z.2.2 ∈ Ioc l b
    · have h' : z.2.2 ∈ Ioc 0 b := ⟨hl.trans h.1,h.2⟩
      simp only [marked, Stein.product, Stein.low, indicator_of_mem h, indicator_of_mem h',
        id_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact (mul_comm _ _).le
    · simp only [marked, indicator_of_notMem h, mul_zero, zero_smul, norm_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0), Stein.product, Stein.low]
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have isq := hi.mono' hm (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle z)
  exact ⟨isq, (integral_mono isq hi hle).trans_eq he⟩

lemma cut_sub_l1 (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (h₂ : α < 2)
    (hl : 0 < l) (hlb : l ≤ b) :
    (∫ ω, ‖F.cut α N l ω - F.cut α N b ω‖ ∂P) ≤
      Real.sqrt ((∫ q, ‖F.val q‖^2) * ∫ z, Stein.low α b 2 z ∂levyMeasure α) := by
  obtain ⟨hs,hle⟩ := F.marked_band_sq ha h₂ hl (hl.trans_le hlb)
  have hm := F.marked_meas α (measurableSet_Ioc (a := l) (b := b))
  have hi := F.marked_band_int ha hl b
  obtain ⟨hs',he⟩ := centered_isometry hN hm hi hs
  erw [integral_congr_ae ((F.cut_sub hN ha hl hlb).mono fun ω e => congrArg norm e)]
  exact (l1_le_sqrt (centered_integrable hN hm hi) hs').trans
    (Real.sqrt_le_sqrt (he.trans_le hle))

omit [CompleteSpace H] [IsSFiniteKernel N] in
lemma cut_high_l1 (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (h₂ : α < 2) :
    (∫ ω, ‖F.cut α N (Stein.cutoff α) ω‖ ∂P) ≤
      2 * ((∫ q, ‖F.val q‖) * ((2-α)/(α-1))) := by
  have hp := noiseScale_pos ha h₂
  have hl : 0 < Stein.cutoff α := inv_pos.mpr hp
  refine (centered_l1_le hN (F.marked_meas α measurableSet_Ioi) (F.marked_above_int ha hl)).trans_eq ?_
  have hhigh (z : ℝ) : ‖noiseScale α * (Ioi (Stein.cutoff α)).indicator id z‖ =
      Stein.high α z := by
    by_cases hz : z ∈ Ioi (Stein.cutoff α)
    · simp only [Stein.high, indicator_of_mem hz, id_eq, Real.norm_eq_abs,
        abs_of_pos (mul_pos hp (hl.trans hz))]
    · simp [Stein.high, hz]
  obtain ⟨hi,he⟩ := Stein.full_high ha h₂
  simp_rw [marked_norm, hhigh, (Stein.separated F.int.norm hi).2, he]

lemma cut_l1 (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (h₂ : α < 2)
    (hl : 0 < l) (hlb : l ≤ Stein.cutoff α) :
    (∫ ω, ‖F.cut α N l ω‖ ∂P) ≤
      Real.sqrt (∫ q, ‖F.val q‖^2) + 2 * ((∫ q, ‖F.val q‖) * ((2-α)/(α-1))) := by
  have h₁ := F.cut_int hN ha hl
  have h₂' := F.cut_int hN ha (hl.trans_le hlb)
  have hs := F.cut_sub_l1 hN ha h₂ hl hlb
  rw [(Stein.full_low (n := 2) ha h₂ (by simpa)).2] at hs
  norm_num [div_self (sub_ne_zero.mpr h₂.ne')] at hs
  refine le_trans ?_ (add_le_add hs (F.cut_high_l1 hN ha h₂))
  erw [← integral_add (h₁.sub h₂').norm h₂'.norm]
  exact integral_mono h₁.norm ((h₁.sub h₂').norm.add h₂'.norm) fun ω =>
    norm_le_norm_sub_add _ _

end Input
end NonlinearEW.Hilbert
