import NonlinearEW.SteinMecke

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {μ : Measure (Atom (Fin d → ℝ))}
  [SigmaFinite μ] {q : Atom (Fin d → ℝ) → ℝ} {Y : Ω → ℝ} {C α l : ℝ}


/-- A deterministic dominator for the one-jump Taylor remainder
yields a bound for a Lipschitz test of a compensated integral. -/
theorem noise_error (hN : SatisfiesMecke N P μ) (hv : 0<v)
    (hm : Measurable q) (hi : Integrable q μ) (hY : Measurable Y) (iY : Integrable Y P)
    (hrep : ∀ᵐ ω ∂P, Y ω = (∫ z, q z ∂N ω) - ∫ z, q z ∂μ)
    {b r : Atom (Fin d → ℝ) → ℝ} (hb : Integrable b μ) (hr : Integrable r μ)
    (hvar : (∫ z, b z ∂μ) = v)
    (hh : ∀ F D : ℝ → ℝ, (∀ x, |F x| ≤ factor v) → (∀ x, |D x| ≤ factor v) →
      (∀ x z, |F (x+z)-F x-z*D x| ≤ factor v*z^2) →
      ∀ z x, |b z*D x - q z*(F (x+q z)-F x)| ≤ r z)
    (hf : LipschitzWith 1 f) :
    |(∫ ω, f (Y ω) ∂P) - ∫ x, f x ∂gaussianReal 0 v| ≤ ∫ z, r z ∂μ := by
  obtain ⟨F,D,hF,hD,bF,bD,ht,hs⟩ := solution hv hf
  have Hd := bounded_int (P:=P) hY hD bD
  have HT : Integrable (fun ω => Y ω * F (Y ω)) P :=
    iY.mul_bdd (hF.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => bF (Y ω))
  let A := Atom (Fin d → ℝ)
  let G (z : A) (ω : Ω) := q z * (F (Y ω + q z)-F (Y ω))
  have hiG (z : A) : Integrable (G z) P :=
    ((bounded_int (P:=P) (hY.add_const (q z)) hF bF).sub
      (bounded_int hY hF bF)).const_mul (q z)
  have hint : Integrable (fun z => ∫ ω, G z ω ∂P) μ := by
    have hme : Measurable (uncurry G) := by unfold G uncurry; fun_prop
    have h0 := (abs_nonneg _).trans (bF 0)
    have hpair : Integrable (uncurry G) (μ.prod P) := by
      refine (hi.abs.mul_prod (integrable_const (factor v+factor v))).mono'
        hme.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      simp only [Real.norm_eq_abs,uncurry,G,abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (bF _) (bF _))) (abs_nonneg _)
    exact hpair.integral_prod_left
  have he : (∫ ω, f (Y ω) ∂P) - ∫ x, f x ∂gaussianReal 0 v =
      ∫ ω, ((v:ℝ)*D (Y ω)-Y ω*F (Y ω)) ∂P := by
    simp_rw [← hs]
    rw [integral_sub (lip_int hf iY) (integrable_const _)]
    simp
  rw [he,integral_sub (Hd.const_mul _) HT,integral_const_mul,mecke hN hm hi hY iY hrep hF bF,
    ← hvar,← integral_mul_const, ← integral_sub (hb.mul_const _) hint]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hb.mul_const _).sub hint).abs hr ?_)
  intro z
  change |b z * (∫ ω, D (Y ω) ∂P) - ∫ ω, G z ω ∂P| ≤ r z
  rw [← integral_const_mul,← integral_sub (Hd.const_mul _) (hiG z)]
  refine abs_integral_le_integral_abs.trans ?_
  have e := integral_mono ((Hd.const_mul (b z)).sub (hiG z)).abs (integrable_const (r z))
    (fun ω => hh F D bF bD ht z (Y ω))
  simpa only [integral_const,probReal_univ,one_smul] using! e
end Stein
end NonlinearEW
