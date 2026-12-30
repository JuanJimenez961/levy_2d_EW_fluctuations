import NonlinearEW.HilbertCountable
import Mathlib.MeasureTheory.Measure.Support

/-!
# Restricting the limiting law to a closed space of compatible observations

We use conull support in a second-countable space for uncountably many
closed testing identities, and Tietze extension to pass from ambient weak
convergence to weak convergence in the closed subspace itself.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Hilbert

lemma ae_all_closed {A E ι : Type*} [MeasurableSpace A] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure A} {X : A → E} (hm : Measurable X) {Q : ι → E → Prop}
    (hc : ∀ i, IsClosed {x | Q i x}) (h : ∀ i, ∀ᵐ ω ∂μ, Q i (X ω)) :
    ∀ᵐ ω ∂μ, ∀ i, Q i (X ω) := by
  have hs : ∀ᵐ x ∂μ.map X, x ∈ (μ.map X).support := Measure.support_mem_ae
  filter_upwards [ae_of_ae_map hm.aemeasurable hs] with ω hw
  intro i
  exact Measure.support_subset_of_isClosed (hc i)
    ((ae_map_iff hm.aemeasurable (hc i).measurableSet).mpr (h i)) hw

variable {E : Type*} [TopologicalSpace E] [NormalSpace E] [MeasurableSpace E] [BorelSpace E]
  [HasOuterApproxClosed E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : (n : ℕ) → Ω n → E} {ν : Measure E} [IsProbabilityMeasure ν]

omit [NormalSpace E] in
lemma limit_mem_closed {S : Set E} (hS : IsClosed S)
    (h : TendstoInDistribution X atTop id P ν) (hx : ∀ n, ∀ᵐ ω ∂P n, X n ω ∈ S) :
    ∀ᵐ x ∂ν, x ∈ S := by
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hS.isOpen_compl
  have hz (n : ℕ) : (P n).map (X n) Sᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hS.measurableSet.compl]
    exact hx n
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id,hz,liminf_const] at hb
  exact nonpos_iff_eq_zero.mp hb

theorem closed_limit {S : Set E} (hS : IsClosed S) (hs : S.Nonempty)
    (hm : ∀ n, Measurable (X n)) (h : TendstoInDistribution X atTop id P ν)
    (hx : ∀ n, ∀ᵐ ω ∂P n, X n ω ∈ S) :
    ∃ (Y : (n : ℕ) → Ω n → S) (ρ : ProbabilityMeasure S),
      (∀ n, Measurable (Y n)) ∧ (∀ n, (fun ω => (Y n ω : E)) =ᵐ[P n] X n) ∧
      (ρ : Measure S).map Subtype.val = ν ∧ TendstoInDistribution Y atTop id P (ρ : Measure S) := by
  classical
  obtain ⟨x₀,h₀⟩ := hs
  let r : E → S := fun x => if h : x ∈ S then ⟨x,h⟩ else ⟨x₀,h₀⟩
  have hr : Measurable r :=
    Measurable.dite (f := id) (g := fun _ => ⟨x₀,h₀⟩) measurable_id measurable_const
      hS.measurableSet
  have er {x : E} (hx : x ∈ S) : (r x : E) = x := by simp [r,hx]
  let Y := fun n => r ∘ X n
  have hY (n) : Measurable (Y n) := hr.comp (hm n)
  have eY (n) : (fun ω => (Y n ω : E)) =ᵐ[P n] X n := (hx n).mono fun _ hx => er hx
  have hν := limit_mem_closed hS h hx
  let ρ : ProbabilityMeasure S := ⟨ν.map r, inferInstance⟩
  have eρ : (ρ : Measure S).map Subtype.val = ν := by
    change (ν.map r).map Subtype.val = ν
    rw [Measure.map_map measurable_subtype_coe hr]
    exact (Measure.map_congr (g := id) (hν.mono fun _ hx => er hx)).trans Measure.map_id
  refine ⟨Y,ρ,hY,eY,eρ,?_⟩
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hY n).aemeasurable) aemeasurable_id).mpr ?_
  intro f
  obtain ⟨g,_,hg⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
    hS.isClosedEmbedding_subtypeVal
  have hfg (x : S) : f x = g x := congrFun hg.symm x
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h g
  have he : (∫ x, f (id x) ∂(ρ : Measure S)) = ∫ x, g (id x) ∂ν := by
    simp only [id_eq, hfg]
    exact (integral_map measurable_subtype_coe.aemeasurable
      g.continuous.aestronglyMeasurable).symm.trans (by rw [eρ])
  rw [he]
  refine ht.congr fun n => integral_congr_ae ?_
  filter_upwards [eY n] with ω hw
  rw [hfg,hw]

end NonlinearEW.Hilbert
