import NonlinearEW.ExpansionCharacteristic

/-! Two Poisson insertions in a bounded function of the first two ordered integrals. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def variation (α : ℝ) (L : Z → Z → ℝ) (z : Z) (n : Env) :=
  single α (L z) n + single α (fun y => L y z) n

def twice (H : ℝ → ℝ → ℝ) (p q k j s v w : ℝ) :=
  (H (j+q+p) (s+w+(v+k)) - H (j+q) (s+w)) -
  (H (j+p) (s+v) - H j s)

def inc (H : ℝ → ℝ → ℝ) (α : ℝ) (f : Z → ℝ) (L : Z → Z → ℝ) (z : Z) (n : Env) :=
  H (single α f n + f z) (double α L n + variation α L z n) -
    H (single α f n) (double α L n)

lemma variation_meas (α : ℝ) (hL : Pair α L) (z : Z) :
    Measurable fun ω => variation α L z (N ω) :=
  (single_meas α (hL.row z)).add (single_meas α (hL.col z))

lemma inc_meas (hL : Pair α L) (hf : Measurable f) {H : ℝ → ℝ → ℝ}
    (hm : Measurable (uncurry H)) (z : Z) :
    Measurable fun ω => inc H α f L z (N ω) := by
  have hj := single_meas (N:=N) α hf
  have hs := double_meas (N:=N) α hL.meas
  exact (hm.comp ((hj.add_const _).prodMk (hs.add (variation_meas α hL z)))).sub
    (hm.comp (hj.prodMk hs))

lemma mixed_bounded (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α))
    (hf : Measurable f) (hi : Integrable f (intensity 2 α))
    {H : ℝ → ℝ → ℝ} (hm : Measurable (uncurry H)) (hb : ∀ j s, |H j s| ≤ C) :
    (∫ ω, double α L (N ω) * H (single α f (N ω)) (double α L (N ω)) ∂P) =
      ∫ z, ∫ y, L z y * ∫ ω,
        twice H (f z) (f y) (L z y + L y z) (single α f (N ω)) (double α L (N ω))
          (variation α L z (N ω)) (variation α L y (N ω)) ∂P
        ∂intensity 2 α ∂intensity 2 α := by
  let A := fun n : Env => H (single α f n) (double α L n)
  have hG := hL.first hN
  have hA : Measurable (fun ω => A (N ω)) :=
    hm.comp ((single_meas α hf).prodMk (double_meas α hL.meas))
  have hD := inserted_meas (N:=N) (X:=A) fun K _ =>
    hm.comp ((single_meas α hf).prodMk (double_meas α hL.meas))
  refine (compInt_mul_observable hN hG.meas hG.pred hG.finite A hA hD
    (fun _ => hb _ _)).trans (integral_congr_ae ?_)
  filter_upwards [hL.integ.prod_right_ae,hL.integ.prod_left_ae] with z hr hc
  have h₀ : (fun ω => innerJump α L z (N ω) *
        (A (N ω + Measure.dirac z) - A (N ω))) =ᵐ[P]
        fun ω => single α (L z) (N ω) * inc H α f L z (N ω) := by
    filter_upwards [ae_finitize_eq hN,hL.insert hN z hc,single_insert hN hf hi] with ω hw hs hj
    simp only [A,inc,variation,innerJump,hw,hs,hj]
  rw [integral_congr_ae h₀]
  have hR := First.const (N:=N) (P:=P) (hL.row z) hr
  have hE := inserted_meas (N:=N) (X:=inc H α f L z) fun K _ => inc_meas hL hf hm z
  have hB (n : Env) : |inc H α f L z n| ≤ C+C :=
    (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))
  refine (compInt_mul_observable hN hR.meas hR.pred hR.finite _ (inc_meas hL hf hm z)
    hE hB).trans (integral_congr_ae ?_)
  filter_upwards [hL.integ.prod_left_ae] with y hy
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hL.insert hN y hy,single_insert hN hf hi,
    single_insert hN (hL.row z) hr,single_insert hN (hL.col z) hc] with ω hs hj h₁ h₂
  simp only [inc,twice,variation,hs,hj,h₁,h₂]
  ring_nf

end NonlinearEW.Sharp.Correction
