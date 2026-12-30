import NonlinearEW.OrderedVisits
import StablePAM.Solution.KernelIndependence
import Mathlib.Probability.Independence.Integration

/-!
# Independence across an ordered visit

A product of propagators before the last visit and the terminal
propagator are functions of disjoint Poisson restrictions. Finitization
is applied on the corresponding restricted intensity measures.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits)
attribute [local irreducible] sol finitize
variable {X : Type} [MeasurableSpace X]
  {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞}
  {s t c T r : ℝ} {n : ℕ} {p : Path X}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {μ : Measure (Atom X)} [SigmaFinite μ]

omit [IsSFiniteKernel N] in
lemma config_ae (hN : SatisfiesMecke N P μ)
    {A : Set (Atom X)} (hA : MeasurableSet A)
    {Z : Type*} {F : Env X → Z} (hf : ∀ m : Env X, F (m.restrict A) = F m) :
    ((F ∘ finitize (μ.restrict A)) ∘ (fun ω => (N ω).restrict A)) =ᵐ[P]
      fun ω => F (N ω) := by
  filter_upwards [ae_finitize_eq (satisfiesMecke_restrict hN hA)] with ω hω
  simp only [Kernel.restrict_apply] at hω
  simp only [Function.comp_apply,hω,hf]

lemma config_indep (hN : SatisfiesMecke N P μ)
    {A B : Set (Atom X)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {F : Env X → Z} {G : Env X → W}
    (hf : ∀ m : Env X, F (m.restrict A) = F m) (hg : ∀ m : Env X, G (m.restrict B) = G m)
    (hm : Measurable (F ∘ finitize (μ.restrict A)))
    (hn : Measurable (G ∘ finitize (μ.restrict B))) :
    IndepFun (fun ω => F (N ω)) (fun ω => G (N ω)) P :=
  ((indepFun_restrict_config hN hA hB hd).comp hm hn).congr
    (config_ae hN hA hf) (config_ae hN hB hg)

lemma sol_restrict_before (w : ℝ → ℝ≥0∞) (c : ℝ) (m : Env X) (q : ℝ × X)
    (ht : q.1 ≤ t) :
    sol ρ w s g c (m.restrict (Prod.fst ⁻¹' Iio t)) q = sol ρ w s g c m q := by
  have hs : (Prod.fst ⁻¹' Ioo s q.1 : Set (Atom X)) ⊆ Prod.fst ⁻¹' Iio t :=
    fun _ hz => hz.2.trans_le ht
  exact (sol_restrict_open_time ρ w g c (m.restrict (Prod.fst ⁻¹' Iio t)) s q).symm.trans
    (by rw [Measure.restrict_restrict_of_subset hs,sol_restrict_open_time])

lemma visits_restrict_before (w : ℝ → ℝ≥0∞) (c : ℝ) (m : Env X) (q : ℝ × X)
    (ht : q.1 ≤ t) (hp : between s n q.1 p) :
    visits ρ w s g c (m.restrict (Prod.fst ⁻¹' Iio t)) n q p =
      visits ρ w s g c m n q p := by
  induction n generalizing p q with
  | zero => exact sol_restrict_before w c m q ht
  | succ n ih =>
    rw [visits,visits,sol_restrict_before _ _ _ q ht,
      ih ((p 0).1,(p 0).2.1) (hp.1.2.le.trans ht) hp.2]

theorem visits_independent (hN : SatisfiesMecke N P μ)
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g)
    (c : ℝ) (a q : ℝ × X) (hp : between s n a.1 p) :
    IndepFun (fun ω => visits ρ w s g c (N ω) n a p)
      (fun ω => sol ρ w a.1 (kprof ρ a.1 a.2) c (N ω) q) P := by
  let A : Set (Atom X) := Prod.fst ⁻¹' Iio a.1
  let B : Set (Atom X) := Prod.fst ⁻¹' Ioo a.1 q.1
  have hA : MeasurableSet A := measurable_fst measurableSet_Iio
  have hB : MeasurableSet B := measurable_fst measurableSet_Ioo
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    (lt_asymm (show _ < a.1 from ha) hb.1)
  refine config_indep (F:=fun m => visits ρ w s g c m n a p)
    (G:=fun m => sol ρ w a.1 (kprof ρ a.1 a.2) c m q) hN hA hB hd
    (fun m => visits_restrict_before w c m a le_rfl hp)
    (fun m => sol_restrict_open_time _ _ _ _ m _ _) ?_ ?_
  · exact visits_measurable (N:=finitize (μ.restrict A)) hρ hw hg s c n a p
  · exact visits_measurable (N:=finitize (μ.restrict B)) hρ hw
      (measurable_kprof _ hρ a.1 a.2) a.1 c 0 q p

theorem visits_moment_step (hN : SatisfiesMecke N P μ)
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g)
    (c : ℝ) (q : ℝ × X) (hp : between s (n+1) q.1 p) (hr : 0 ≤ r) :
    (∫⁻ ω, visits ρ w s g c (N ω) (n+1) q p ^ r ∂P) =
      (∫⁻ ω, visits ρ w s g c (N ω) n ((p 0).1,(p 0).2.1) (rest p) ^ r ∂P) *
      (∫⁻ ω, sol ρ w (p 0).1 (kprof ρ (p 0).1 (p 0).2.1) c (N ω) q ^ r ∂P) := by
  let a := ((p 0).1,(p 0).2.1)
  have h := visits_independent hN hρ hw hg c a q hp.2
  have hf := visits_measurable (N:=N) hρ hw hg s c n a (rest p)
  have hj := visits_measurable (N:=N) hρ hw (measurable_kprof _ hρ a.1 a.2) a.1 c 0 q p
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hf.pow_const r)
    (hj.pow_const r) (h.comp (measurable_id.pow_const r) (measurable_id.pow_const r))
  simp only [visits,ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact he

end NonlinearEW.Ordered
