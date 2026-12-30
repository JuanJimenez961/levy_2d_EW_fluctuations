import NonlinearEW.PositiveMarginal
import NonlinearEW.PositiveFourth
import NonlinearEW.OrderedIsometry

/-!
# One coordinate of a family of ordered kernels

The top time can depend on the parameter. After taking out the
latest visit this also handles the inner integrals, with the extracted
visit acting as an extra parameter.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Moment
open NonlinearEW.Ordered (Domain simplex before)
variable {A : Type} [MeasurableSpace A] {ν : Measure A} [SigmaFinite ν]
    {X : Type} [MeasurableSpace X] [Zero X]
    {μ : Measure (Atom X)} [SigmaFinite μ]
    {k : ℕ} {T : A → ℝ} {F : A → Ordered.Path X → ℝ}

def cut (T : A → ℝ) (F : A → Ordered.Path X → ℝ)
    (v : A × Atom X) : Ordered.Path X → ℝ :=
  if v.2.1 < T v.1 then Ordered.slice (F v.1) v.2 else 0

omit [Zero X] in
theorem cut_meas (ht : Measurable T) (hf : Measurable (uncurry F)) :
    Measurable (uncurry (cut T F)) := by
  have he : uncurry (cut T F) = fun v =>
      if v.1.2.1 < T v.1.1 then F v.1.1 (push v.1.2 v.2) else 0 := by
    funext v
    by_cases hv : v.1.2.1 < T v.1.1 <;> simp [uncurry,cut,hv,Ordered.slice]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_fst.snd.fst (ht.comp measurable_fst.fst))
    (hf.comp (measurable_fst.fst.prodMk
      (Ordered.measurable_push measurable_fst.snd measurable_snd))) measurable_const

omit [MeasurableSpace A] in
theorem step_cut (μ : Measure (Atom X)) [SigmaFinite μ] (k : ℕ) (T : A → ℝ)
    (F : A → Ordered.Path X → ℝ) (a : A) (z : Atom X) (m : Ordered.Env X) :
    Ordered.step μ k (T a) (F a) z m = Ordered.I μ k z.1 (cut T F (a,z)) m := by
  by_cases hz : z.1 < T a
  · simp [Ordered.step,cut,hz]
  · simp [Ordered.step,cut,hz,Ordered.I_zero_kernel]

theorem measurableSet_domain (k : ℕ) (ht : Measurable T) (hf : Measurable (uncurry F)) :
    MeasurableSet {a | Domain (simplex μ k (T a)) (F a)} := by
  let J (n : ℕ) (a : A) := ∫⁻ p, ‖F a p‖ₑ ^ n ∂simplex μ k (T a)
  have hJ (n : ℕ) : Measurable (J n) :=
    Ordered.measurable_simplex_lintegral k ht (hf.eNorm.pow_const n)
  have he : {a | Domain (simplex μ k (T a)) (F a)} = {a | J 1 a ≠ ∞} ∩ {a | J 2 a ≠ ∞} := by
    ext a
    have h1 : J 1 a = ∫⁻ p, ‖F a p‖ₑ ∂simplex μ k (T a) := by simp [J]
    change Domain _ _ ↔ J 1 a ≠ ∞ ∧ J 2 a ≠ ∞
    rw [h1]
    exact ⟨fun h => ⟨h.first,h.second⟩, fun h => Domain.of_moments
      (hf.comp (measurable_const.prodMk measurable_id)) h.1 h.2⟩
  rw [he]
  exact ((hJ 1) (measurableSet_singleton ∞)).compl.inter
    ((hJ 2) (measurableSet_singleton ∞)).compl

omit [SigmaFinite ν] in
theorem cut_domain (ht : Measurable T) (hf : Measurable (uncurry F))
    (hd : ∀ᵐ a ∂ν, Domain (simplex μ (k+1) (T a)) (F a)) :
    ∀ᵐ v ∂ν.prod μ, Domain (simplex μ k v.2.1) (cut T F v) := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_domain k measurable_snd.fst (cut_meas ht hf))]
  filter_upwards [hd] with a ha
  filter_upwards [(ae_restrict_iff' (Ordered.past_meas _)).mp ha.slice] with z hz
  by_cases h : z.1 < T a
  · simp only [cut,ite_eq_left h]
    exact hz h
  · simp only [cut,ite_eq_right h]
    exact ⟨measurable_zero,integrable_zero _ _ _,MemLp.zero⟩

theorem cut_domain_fixed (ht : Measurable T) (hf : Measurable (uncurry F))
    (hd : ∀ᵐ a ∂ν, Domain (simplex μ (k+1) (T a)) (F a)) :
    ∀ᵐ z ∂μ, ∀ᵐ a ∂ν, Domain (simplex μ k z.1) (cut T F (a,z)) := by
  have h := cut_domain ht hf hd
  rw [← Measure.prod_swap (μ := μ) (ν := ν)] at h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h)


def orderedSquare (k : ℕ) (t : ℝ) (f : Ordered.Path X → ℝ) : Ordered.Path X → ℝ≥0∞ :=
  {p | before k t p}.indicator fun p => ‖f p‖ₑ ^ 2

def density (ν : Measure A) (k : ℕ) (T : A → ℝ) (F : A → Ordered.Path X → ℝ)
    (p : Ordered.Path X) := ∫⁻ a, orderedSquare k (T a) (F a) p ∂ν

omit [Zero X] in
theorem square_meas (k : ℕ) (ht : Measurable T) (hf : Measurable (uncurry F)) :
    Measurable fun v : A × Ordered.Path X => orderedSquare k (T v.1) (F v.1) v.2 := by
  have he : (fun v : A × Ordered.Path X => orderedSquare k (T v.1) (F v.1) v.2) =
      {v | before k (T v.1) v.2}.indicator (fun v => ‖uncurry F v‖ₑ ^ 2) := by
    funext v
    by_cases hv : before k (T v.1) v.2 <;> simp [orderedSquare,indicator,hv,uncurry]
  rw [he]
  exact (hf.eNorm.pow_const (2:ℕ)).indicator
    (Ordered.measurableSet_before k (ht.comp measurable_fst) measurable_snd)

omit [Zero X] in
theorem density_meas (ν : Measure A) [SigmaFinite ν] (k : ℕ)
    (ht : Measurable T) (hf : Measurable (uncurry F)) :
    Measurable (density ν k T F) :=
  (square_meas k ht hf).lintegral_prod_left'

omit [MeasurableSpace A] [MeasurableSpace X] [Zero X] in
theorem square_cut (k : ℕ) (T : A → ℝ) (F : A → Ordered.Path X → ℝ)
    (a : A) (z : Atom X) (p : Ordered.Path X) :
    orderedSquare k z.1 (cut T F (a,z)) p = orderedSquare (k+1) (T a) (F a) (push z p) := by
  by_cases hz : z.1 < T a <;> by_cases hp : before k z.1 p <;>
    simp [orderedSquare,indicator,Ordered.before,hz,hp,cut,Ordered.slice]

omit [SigmaFinite ν] [MeasurableSpace X] [Zero X] in
theorem density_fixed (k : ℕ) (T : A → ℝ) (F : A → Ordered.Path X → ℝ)
    (z : Atom X) :
    density ν k (fun _ => z.1) (fun a => cut T F (a,z)) =
      fun p => density ν (k+1) T F (push z p) := by
  funext p
  exact lintegral_congr fun a => square_cut k T F a z p

omit [Zero X] in
theorem density_free (μ : Measure (Atom X)) [SigmaFinite μ] (k : ℕ)
    (ht : Measurable T) (hf : Measurable (uncurry F)) :
    density (ν.prod μ) k (fun v => v.2.1) (cut T F) =
      fun p => ∫⁻ z, density ν (k+1) T F (push z p) ∂μ := by
  funext p
  have hm : Measurable fun v : A × Atom X => orderedSquare k v.2.1 (cut T F v) p :=
    (square_meas k measurable_snd.fst (cut_meas ht hf)).comp
      (measurable_id.prodMk measurable_const)
  unfold density
  rw [lintegral_prod_symm _ hm.aemeasurable]
  exact lintegral_congr fun z => lintegral_congr fun a => square_cut k T F a z p

end Moment
end NonlinearEW.Positive
