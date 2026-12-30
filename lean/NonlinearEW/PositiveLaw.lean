import NonlinearEW.PositiveMinimum

/-!
# Lebesgue integrals on the ordered configurations

A path with `n` entries integrates over the first `n` gaps and weights
with the product of Lebesgue gap measures and exponential weight measures.
The unused coordinates in the path are fixed at zero.
-/
open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def marks : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun y => ENNReal.ofReal (exp (-y)))

instance : SFinite marks := by unfold marks; infer_instance

theorem marks_tail {u : ℝ} (hu : 0 ≤ u) : marks (Ici u) = ENNReal.ofReal (exp (-u)) := by
  rw [marks, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_self_of_subset_left (Ici_subset_Ici.mpr hu),
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi u)
      (Eventually.of_forall fun _ => (exp_pos _).le), integral_exp_neg_Ioi]

def raw : ℕ → Measure Path
  | 0 => Measure.dirac (fun _ => (0,0))
  | n+1 => ((volume.prod marks).prod (raw n)).map (fun a => push a.1 a.2)

instance raw_sfinite (n : ℕ) : SFinite (raw n) := by
  induction n with
  | zero => rw [raw]; infer_instance
  | succ n ih => rw [raw]; infer_instance

def gaps (n : ℕ) (t : ℝ) : Measure Path := (raw n).restrict {p | above n t p}

instance gaps_sfinite (n : ℕ) (t : ℝ) : SFinite (gaps n t) := by unfold gaps; infer_instance

theorem measurable_above (n : ℕ) (t : ℝ) : MeasurableSet {p | above n t p} :=
  measurableSet_above n measurable_const measurable_id

theorem gaps_ae (n : ℕ) (t : ℝ) : ∀ᵐ p ∂gaps n t, above n t p :=
  ae_restrict_mem (measurable_above _ _)

theorem gaps_zero (t : ℝ) : gaps 0 t = Measure.dirac (fun _ => (0,0)) := by
  simp [gaps, above, raw]

theorem raw_step {F : Path → ℝ≥0∞} (n : ℕ) (hF : Measurable F) :
    (∫⁻ p, F p ∂raw (n+1)) =
      ∫⁻ x : ℝ, ∫⁻ y, ∫⁻ p, F (push (x,y) p) ∂raw n ∂marks := by
  have hm : Measurable (fun a : Step × Path => F (push a.1 a.2)) :=
    hF.comp (show Measurable (fun a : Step × Path => push a.1 a.2) by fun_prop)
  rw [raw, lintegral_map hF (by fun_prop), lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]

theorem gaps_step {F : Path → ℝ≥0∞} (n : ℕ) (t : ℝ) (hF : Measurable F) :
    (∫⁻ p, F p ∂gaps (n+1) t) =
      ∫⁻ x in Ici t, ∫⁻ y, ∫⁻ p, F (push (x,y) p) ∂gaps n t ∂marks := by
  classical
  rw [gaps, ← lintegral_indicator (measurable_above _ _), raw_step n (hF.indicator (measurable_above _ _)),
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases h : t ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Ici t from h)]
    refine lintegral_congr fun y => ?_
    rw [gaps, ← lintegral_indicator (measurable_above _ _)]
    refine lintegral_congr fun p => ?_
    simp [Set.indicator, above, h]
  · simp [Set.indicator, above, h]

/-- Joint measurability when the lower cutoff also varies. -/
@[fun_prop] theorem measurable_gaps {X : Type} [MeasurableSpace X] (n : ℕ)
    {t : X → ℝ} {F : X → Path → ℝ≥0∞}
    (ht : Measurable t) (hF : Measurable (Function.uncurry F)) :
    Measurable fun x => ∫⁻ p, F x p ∂gaps n (t x) := by
  have hm := hF.indicator (measurableSet_above n (ht.comp measurable_fst) measurable_snd)
  simp_rw [gaps, ← lintegral_indicator (measurable_above _ _)]
  exact hm.lintegral_prod_right'

theorem gaps_restrict {x t : ℝ} (h : t ≤ x) (n : ℕ) :
    (gaps n t).restrict {p | above n x p} = gaps n x := by
  rw [gaps, Measure.restrict_restrict (measurable_above _ _),
    inter_eq_self_of_subset_left (show {p | above n x p} ⊆ {p | above n t p}
      from fun _ hp => above_mono hp h)]
  rfl

theorem gaps_partition {x t : ℝ} (h : t ≤ x) (n : ℕ) (F : Path → ℝ≥0∞) :
    (∫⁻ p, F p ∂gaps n t) =
    (∫⁻ p, F p ∂gaps n x) + ∫⁻ p, {q | above n x q}ᶜ.indicator F p ∂gaps n t := by
  rw [lintegral_indicator (measurable_above n x).compl,
    ← gaps_restrict h n, lintegral_add_compl _ (measurable_above n x)]

theorem ordered_swap {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (t : ℝ) {F : ℝ → X → ℝ → ℝ≥0∞}
    (hF : Measurable (fun z : ℝ × X × ℝ => F z.1 z.2.1 z.2.2)) :
    (∫⁻ x in Ici t, ∫⁻ y, (∫⁻ b in Ici t, if b < x then F x y b else 0) ∂μ) =
    (∫⁻ b in Ici t, ∫⁻ x in Ici b, ∫⁻ y, F x y b ∂μ) := by
  have hG : Measurable (fun p : (ℝ × X) × ℝ =>
      if p.2 < p.1.1 then F p.1.1 p.1.2 p.2 else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (hF.comp (show Measurable (fun p : (ℝ × X) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop))
      measurable_const
  let ν := volume.restrict (Ici t)
  have hG' := hG.lintegral_prod_right' (ν := ν)
  have htr : (∫⁻ z, ∫⁻ b, (if b < z.1 then F z.1 z.2 b else 0) ∂ν ∂ν.prod μ) =
     ∫⁻ b, ∫⁻ z, (if b < z.1 then F z.1 z.2 b else 0) ∂ν.prod μ ∂ν :=
    lintegral_lintegral_swap hG.aemeasurable
  rw [lintegral_prod _ hG'.aemeasurable] at htr
  refine htr.trans (setLIntegral_congr_fun measurableSet_Ici ?_)
  intro b hb
  have hmb : Measurable (fun z : ℝ × X => if b < z.1 then F z.1 z.2 b else 0) :=
    hG.comp (measurable_id.prodMk measurable_const)
  dsimp only
  rw [lintegral_prod _ hmb.aemeasurable, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have he : ν.restrict (Ioi b) = volume.restrict (Ioi b) := by
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hb))]
  rw [← he, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases h : b < x <;> simp [h, Set.indicator]

end NonlinearEW.Positive
