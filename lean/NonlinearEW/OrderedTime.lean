import NonlinearEW.OrderedImprove

/-!
# Translation of the starting time

The Poisson intensity is invariant under this shift. The covariance
of the cutoff solution holds for every background measure.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

section Translation

variable {X : Type} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom X)}
  {ν : Measure (X × ℝ)}

def clockShift (X : Type) [MeasurableSpace X] (s : ℝ) : Atom X ≃ᵐ Atom X :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.addRight (-s)) (MeasurableEquiv.refl _)

theorem clockShift_apply (s : ℝ) (z : Atom X) : clockShift X s z = (z.1 - s,z.2) := by
  rw [sub_eq_add_neg]
  rfl

theorem clockShift_invariant [SFinite ν] (s : ℝ) :
    ((volume : Measure ℝ).prod ν).map (clockShift X s) = volume.prod ν := by
  have he : (clockShift X s : Atom X → Atom X) = Prod.map (· + -s) id := rfl
  rw [he,← Measure.map_prod_map _ _ (measurable_add_const _) measurable_id,
    Measure.map_id,Measure.IsAddRightInvariant.map_add_right_eq_self]

omit [IsProbabilityMeasure P] in
theorem clockShift_mecke [SFinite ν] (hN : SatisfiesMecke N P (volume.prod ν)) (s : ℝ) :
    SatisfiesMecke (N.map (clockShift X s)) P (volume.prod ν) := by
  simpa only [clockShift_invariant] using satisfiesMecke_map hN (clockShift X s)

theorem clockShift_law [SigmaFinite ν] (hN : SatisfiesMecke N P (volume.prod ν))
    {F : Env X → ℝ≥0∞} (hF : Measurable F) (s : ℝ) :
    (∫⁻ ω, F ((N.map (clockShift X s)) ω) ∂P) = ∫⁻ ω, F (N ω) ∂P := by
  rw [← lintegral_map hF (N.map (clockShift X s)).measurable,← lintegral_map hF N.measurable,
    map_eq_of_satisfiesMecke (clockShift_mecke hN s) hN]

def shifted (s : ℝ) (g : ℝ × X → ℝ≥0∞) (q : ℝ × X) := g (q.1 - s,q.2)

variable (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (s : ℝ)
  (g : ℝ × X → ℝ≥0∞) (m : Env X)

lemma chain_clockShift (n : ℕ) (q : ℝ × X) :
    chain ρ w 0 g (m.map (clockShift X s)) n (q.1-s,q.2) =
      chain ρ w s (shifted s g) m n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [chain]
    rw [lintegral_map_equiv _ (clockShift X s)]
    refine lintegral_congr fun z => ?_
    simp only [clockShift_apply,ih (z.1,z.2.1)]
    simp only [link,sub_pos,sub_lt_sub_iff_right,sub_sub_sub_cancel_right]

theorem sol_clockShift (c : ℝ) (q : ℝ × X) :
    sol ρ w 0 g c (m.map (clockShift X s)) (q.1-s,q.2) =
      sol ρ w s (shifted s g) c m q := by
  simp only [sol,sub_zero,chain_clockShift ρ w s g m _ q]

theorem solK_clockShift (c : ℝ) (q : ℝ × X) (y : X) :
    sol ρ w 0 (kprof ρ 0 y) c (m.map (clockShift X s)) (q.1-s,q.2) =
      sol ρ w s (kprof ρ s y) c m q := by
  rw [sol_clockShift ρ w s _ m c q]
  have h : shifted s (kprof ρ 0 y) = kprof ρ s y :=
    funext fun a => by simp only [shifted,kprof,sub_zero]
  rw [h]

end Translation
end NonlinearEW.Ordered
