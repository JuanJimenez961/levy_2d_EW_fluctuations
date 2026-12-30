import NonlinearEW.OrderedLaw

/-!
# Slicing ordered kernels at the latest atom

Fubini for the ordered simplex and the common L¹ and L² domain.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {k : ℕ} {t : ℝ} {F : Path X → ℝ}

def past (t : ℝ) : Set (Atom X) := {z | z.1 < t}

omit [Zero X] in
lemma past_meas (t : ℝ) : MeasurableSet (past (X:=X) t) :=
  measurableSet_lt measurable_fst measurable_const

def slice (F : Path X → ℝ) (z : Atom X) (p : Path X) := F (push z p)

omit [Zero X] in
lemma measurable_slice (hF : Measurable F) (z : Atom X) : Measurable (slice F z) :=
  hF.comp (measurable_push measurable_const measurable_id)

/-- Kernels for which both pathwise and Hilbert space integrals are available. -/
structure Domain {A : Type*} [MeasurableSpace A] (ν : Measure A) (f : A → ℝ) : Prop where
  meas : Measurable f
  int : Integrable f ν
  lp : MemLp f 2 ν

section
variable {A : Type*} [MeasurableSpace A] {ν : Measure A} {f g : A → ℝ}

lemma Domain.first (hf : Domain ν f) : (∫⁻ a, ‖f a‖ₑ ∂ν) ≠ ∞ :=
  hf.int.hasFiniteIntegral.ne

lemma Domain.second (hf : Domain ν f) : (∫⁻ a, ‖f a‖ₑ ^ 2 ∂ν) ≠ ∞ := by
  have hi := (memLp_two_iff_integrable_sq hf.lp.aestronglyMeasurable).mp hf.lp
  simp_rw [← eNorm_pow]
  exact hi.hasFiniteIntegral.ne

lemma Domain.of_moments (hf : Measurable f) (h₁ : (∫⁻ a, ‖f a‖ₑ ∂ν) ≠ ∞)
    (h₂ : (∫⁻ a, ‖f a‖ₑ ^ 2 ∂ν) ≠ ∞) : Domain ν f := by
  refine ⟨hf,⟨hf.aestronglyMeasurable,h₁.lt_top⟩,
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ⟨(hf.pow_const (2:ℕ)).aestronglyMeasurable,?_⟩⟩
  simp_rw [← eNorm_pow] at h₂
  exact h₂.lt_top

lemma Domain.add (hf : Domain ν f) (hg : Domain ν g) : Domain ν (fun a => f a + g a) :=
  ⟨hf.meas.add hg.meas,hf.int.add hg.int,hf.lp.add hg.lp⟩

lemma Domain.sub (hf : Domain ν f) (hg : Domain ν g) : Domain ν (fun a => f a - g a) :=
  ⟨hf.meas.sub hg.meas,hf.int.sub hg.int,hf.lp.sub hg.lp⟩

lemma Domain.integrable_mul (hf : Domain ν f) (hg : Domain ν g) :
    Integrable (fun a => f a * g a) ν := hf.lp.integrable_mul hg.lp

end

variable [SFinite μ]

theorem integral_simplex_step (hF : Measurable F) (hi : Integrable F (simplex μ (k+1) t)) :
    (∫ p, F p ∂simplex μ (k+1) t) =
      ∫ z in past t, ∫ p, slice F z p ∂simplex μ k z.1 ∂μ := by
  let D := {p : Path X | before (k+1) t p}
  have hd : MeasurableSet D := measurable_before _ _
  let A := fun a : Atom X × Path X => push a.1 a.2
  have ha : Measurable A := measurable_push measurable_fst measurable_snd
  have hfi : Integrable (D.indicator F) ((μ.prod (raw μ k)).map A) :=
    (integrable_indicator_iff hd).mpr (by simpa only [simplex,raw,IntegrableOn,D,A] using hi)
  have hi' := (integrable_map_measure (hF.indicator hd).aestronglyMeasurable ha.aemeasurable).mp hfi
  rw [simplex,← integral_indicator hd,raw, integral_map ha.aemeasurable
    (hF.indicator hd).aestronglyMeasurable, ← integral_indicator (past_meas t)]
  refine (integral_prod _ hi').trans ?_
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ past t
  · rw [indicator_of_mem hz, simplex, ← integral_indicator (measurable_before _ _)]
    apply integral_congr_ae
    filter_upwards with p
    change D.indicator F (push z p) = _
    by_cases hp : before k z.1 p
    · rw [indicator_of_mem (show push z p ∈ D from ⟨hz,hp⟩),indicator_of_mem hp]
      rfl
    · rw [indicator_of_notMem (show push z p ∉ D from fun h => hp h.2),indicator_of_notMem hp]
  · rw [indicator_of_notMem hz]
    have he (p : Path X) : D.indicator F (push z p) = 0 :=
      indicator_of_notMem (show push z p ∉ D from fun h => hz h.1) _
    simp only [comp_apply,A,he,integral_zero]

lemma slice_finite {G : Path X → ℝ≥0∞} (hG : Measurable G)
    (hi : (∫⁻ p, G p ∂simplex μ (k+1) t) ≠ ∞) :
    ∀ᵐ z ∂μ.restrict (past t), (∫⁻ p, G (push z p) ∂simplex μ k z.1) ≠ ∞ := by
  rw [simplex_step _ _ hG] at hi
  have hm : Measurable (fun a : Atom X × Path X => G (push a.1 a.2)) :=
    hG.comp (measurable_push measurable_fst measurable_snd)
  exact (ae_lt_top (measurable_simplex_lintegral _ measurable_fst hm) hi).mono fun _ h => h.ne

lemma integrable_slice (hF : Measurable F) (hi : Integrable F (simplex μ (k+1) t)) :
    ∀ᵐ z ∂μ.restrict (past t), Integrable (slice F z) (simplex μ k z.1) := by
  filter_upwards [slice_finite (k:=k) (μ:=μ) (t:=t) hF.eNorm hi.hasFiniteIntegral.ne] with z hz
  exact ⟨(measurable_slice hF z).aestronglyMeasurable,hz.lt_top⟩

lemma Domain.slice (hf : Domain (simplex μ (k+1) t) F) :
    ∀ᵐ z ∂μ.restrict (past t), Domain (simplex μ k z.1) (Ordered.slice F z) := by
  filter_upwards [integrable_slice hf.meas hf.int,
    slice_finite (k:=k) (μ:=μ) (t:=t) (hf.meas.eNorm.pow_const (2:ℕ)) hf.second] with z hi hs
  exact of_moments (measurable_slice hf.meas z) hi.hasFiniteIntegral.ne hs

end NonlinearEW.Ordered
