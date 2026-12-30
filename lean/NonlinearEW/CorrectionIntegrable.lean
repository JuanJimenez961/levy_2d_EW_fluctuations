import NonlinearEW.CorrectionMixed

/-! Integrability of two insertions on a finite band. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def impulse (P : Measure Ω) (N : Kernel Ω Z) (α : ℝ) (L : Z → Z → ℝ) (f : Z → ℝ)
    (H : ℝ → ℝ → ℝ) (z y : Z) :=
  ∫ ω, twice H (f z) (f y) (L z y + L y z) (single α f (N ω)) (double α L (N ω))
          (variation α L z (N ω)) (variation α L y (N ω)) ∂P

lemma varying_meas (α : ℝ) {A : Z → Z → ℝ} (hm : Measurable (uncurry A)) :
    Measurable (fun v : Z × Ω => single α (A v.1) (N v.2)) := by
  let κ : Kernel (Z × Ω) Z := N.comap (@Prod.snd Z Ω) measurable_snd
  have h : Measurable (uncurry (fun v : Z × Ω => A v.1)) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right (κ:=κ)).measurable.sub
    (h.stronglyMeasurable.integral_kernel_prod_right (κ:=Kernel.const _ (intensity 2 α))).measurable

lemma both_meas (hL : Pair α L) :
    Measurable fun v : Z × Ω => variation α L v.1 (N v.2) :=
  (varying_meas α hL.meas).add (varying_meas α (A:=fun z y => L y z)
    (hL.meas.comp measurable_swap))

lemma impulse_meas (hL : Pair α L) (hf : Measurable f) {H : ℝ → ℝ → ℝ}
    (hm : Measurable (uncurry H)) :
    Measurable (uncurry (impulse P N α L f H)) := by
  let B := fun v : (Z × Z) × Ω =>
     twice H (f v.1.1) (f v.1.2) (L v.1.1 v.1.2 + L v.1.2 v.1.1) (single α f (N v.2))
       (double α L (N v.2)) (variation α L v.1.1 (N v.2)) (variation α L v.1.2 (N v.2))
  have hh : Measurable B := by
    have hj := (single_meas (N:=N) α hf).comp (@measurable_snd (Z × Z) Ω inferInstance inferInstance)
    have hs := (double_meas (N:=N) α hL.meas).comp (@measurable_snd (Z × Z) Ω inferInstance inferInstance)
    have hv := both_meas (N:=N) hL
    have hv₁ := hv.comp ((@measurable_fst (Z × Z) Ω inferInstance inferInstance).fst.prodMk measurable_snd)
    have hv₂ := hv.comp ((@measurable_fst (Z × Z) Ω inferInstance inferInstance).snd.prodMk measurable_snd)
    have h₁ := hf.comp (@measurable_fst (Z × Z) Ω inferInstance inferInstance).fst
    have h₂ := hf.comp (@measurable_fst (Z × Z) Ω inferInstance inferInstance).snd
    have hk := (hL.meas.add (hL.meas.comp measurable_swap)).comp (@measurable_fst (Z × Z) Ω inferInstance inferInstance)
    exact ((hm.comp (((hj.add h₂).add h₁).prodMk ((hs.add hv₂).add (hv₁.add hk)))).sub
      (hm.comp ((hj.add h₂).prodMk (hs.add hv₂)))).sub
        ((hm.comp ((hj.add h₁).prodMk (hs.add hv₁))).sub (hm.comp (hj.prodMk hs)))
  exact (hh.stronglyMeasurable.integral_prod_right').measurable

def U (s v w k : ℝ) := (|s|+|w|+(|v|+|k|)+(|s|+|w|)) + ((|s|+|v|)+|s|)

lemma twice_le {H : ℝ → ℝ → ℝ} (hb : ∀ j s, |H j s| ≤ |s|) (p q k j s v w : ℝ) :
    |twice H p q k j s v w| ≤ U s v w k :=
  (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((hb _ _).trans
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))))
    ((hb _ _).trans (abs_add_le _ _)))) ((abs_sub _ _).trans
      (add_le_add ((hb _ _).trans (abs_add_le _ _)) (hb _ _))))

def RowOK (P : Measure Ω) (N : Kernel Ω Z) (α : ℝ) (L : Z → Z → ℝ) (C : ℝ) (z : Z) :=
  Integrable (fun ω => variation α L z (N ω)) P ∧
    (∫ ω, |variation α L z (N ω)| ∂P) ≤ C

def rowCost (P : Measure Ω) (N : Kernel Ω Z) (α : ℝ) (L : Z → Z → ℝ) (C : ℝ) :=
  4 * (∫ ω, |double α L (N ω)| ∂P) + 6*C

lemma U_bound (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α))
    {z y : Z} (hz : RowOK P N α L C z) (hy : RowOK P N α L C y)
    (hl : ∀ z y, |L z y| ≤ C) :
    let A := fun ω => U (double α L (N ω)) (variation α L z (N ω))
      (variation α L y (N ω)) (L z y+L y z)
    Integrable A P ∧ (∫ ω, A ω ∂P) ≤ rowCost P N α L C := by
  have hs : Integrable (fun ω => |double α L (N ω)|) P := ((hL.first hN).integrable hN).abs
  have hv := hz.1.abs
  have hw := hy.1.abs
  have hk := integrable_const (μ:=P) |L z y + L y z|
  constructor
  · exact (((hs.add hw).add (hv.add hk)).add (hs.add hw)).add ((hs.add hv).add hs)
  · dsimp only [U,rowCost]
    erw [integral_add (((hs.add hw).add (hv.add hk)).add (hs.add hw)) ((hs.add hv).add hs),
      integral_add' ((hs.add hw).add (hv.add hk)) (hs.add hw),
      integral_add' (hs.add hw) (hv.add hk),integral_add' hs hw,integral_add' hv hk,
      integral_add' (hs.add hv) hs,integral_add' hs hv,integral_const,probReal_univ,one_smul]
    linarith [hz.2,hy.2,(abs_add_le (L z y) (L y z)).trans (add_le_add (hl z y) (hl y z))]

end NonlinearEW.Sharp.Correction
