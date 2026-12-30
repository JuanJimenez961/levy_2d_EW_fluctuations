import NonlinearEW.OrderedProduct
import StablePAM.Noise.DisjointNoise

/-!
# Localization of ordered integrals

A kernel supported on rows of a measurable region gives a random
variable determined by the Poisson restriction to that region. This
passes to the square-integrable extension via a measurable subsequential
limit. In particular, sums over disjoint time blocks are independent.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}
open NonlinearEW.Positive.Moment (spanCut spanCut_domain spanCut_tendsto)
open scoped RealInnerProductSpace

lemma I_restrict (hf : Inside k A F) {m : Env X}
    (hm : finitize μ m = m) (hr : finitize μ (m.restrict A) = m.restrict A) :
    I μ k t F (m.restrict A) = I μ k t F m := by
  induction k generalizing t F with
  | zero => rfl
  | succ k ih =>
    have he (z : Atom X) : step μ k t F z (m.restrict A) = step μ k t F z m := by
      by_cases hz : z.1 < t
      · rw [step_lt hz,step_lt hz,ih (hf.slice z)]
      rw [step_not_lt hz,step_not_lt hz]
    have hs (z : Atom X) (hz : z ∉ A) : step μ k t F z m = 0 := by
      by_cases hu : z.1 < t
      · rw [step_lt hu,hf.slice_zero hz,I_zero_kernel]
      exact step_not_lt hu _
    rw [I_succ,I_succ,hr,hm]
    simp only [compInt,he]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]

omit [Zero X] [IsSFiniteKernel N] in
lemma restricted_finitize (hN : SatisfiesMecke N P μ) :
    ∀ᵐ ω ∂P, ∀ A : Set (Atom X), finitize μ ((N ω).restrict A) = (N ω).restrict A := by
  have hf := ae_all_iff.mpr fun i =>
    ae_count_lt_top hN (measurableSet_finPart _ i) (measure_finPart_ne_top _ i)
  filter_upwards [hf] with ω hw
  intro A
  exact finitize_apply_of_ne_top _ (fun i =>
    ne_top_of_le_ne_top (hw i).ne (Measure.restrict_le_self _))

/-- The variable has a version which reads only the specified set. -/
def Determined (N : Kernel Ω (Atom X)) (P : Measure Ω) (A : Set (Atom X))
    (Y : Ω → ℝ) : Prop :=
  ∃ f : Env X → ℝ, Measurable f ∧ (fun ω => f ((N ω).restrict A)) =ᵐ[P] Y

theorem Square.determined (hF : Square (simplex μ k t) F) (hN : SatisfiesMecke N P μ)
    (h : Inside k A F) : Determined N P A (hF.variableL2 hN) := by
  obtain ⟨a,_,ha⟩ := (hF.span_limit hN).exists_seq_tendsto_ae
  let g i := spanCut (simplex μ k t) F (a i)
  refine ⟨fun m => liminf (fun i => I μ k t (g i) m) atTop,
    Measurable.liminf (fun i => measurable_I (spanCut_domain hF.meas hF.lp (a i)).meas),?_⟩
  filter_upwards [ha,ae_finitize_eq hN,restricted_finitize hN] with ω hw hm hr
  have he (i : ℕ) : I μ k t (g i) ((N ω).restrict A) = I μ k t (g i) (N ω) :=
    I_restrict (h.span _ _) hm (hr A)
  simp only [he]
  exact hw.liminf_eq

section
variable {Y Z : Ω → ℝ}

omit [Zero X] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Determined.const (r : ℝ) : Determined N P A (fun _ => r) :=
  ⟨fun _ => r,measurable_const,EventuallyEq.rfl⟩

omit [Zero X] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Determined.congr (h : Determined N P A Y) (he : Y =ᵐ[P] Z) :
    Determined N P A Z := by
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨f,hf,hf'.trans he⟩

omit [Zero X] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Determined.mono (h : Determined N P A Y) (ha : MeasurableSet A) (hab : A ⊆ B) :
    Determined N P B Y := by
  obtain ⟨f,hf,hf'⟩ := h
  refine ⟨fun m => f (m.restrict A),hf.comp (measurable_restrict_measure ha),?_⟩
  simp only [Measure.restrict_restrict_of_subset hab]
  exact hf'

omit [Zero X] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Determined.add (h : Determined N P A Y) (h' : Determined N P A Z) :
    Determined N P A (fun ω => Y ω + Z ω) := by
  obtain ⟨f,hf,hf'⟩ := h
  obtain ⟨g,hg,hg'⟩ := h'
  exact ⟨_,hf.add hg,hf'.add hg'⟩

omit [Zero X] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Determined.mul (h : Determined N P A Y) (h' : Determined N P A Z) :
    Determined N P A (fun ω => Y ω * Z ω) := by
  obtain ⟨f,hf,hf'⟩ := h
  obtain ⟨g,hg,hg'⟩ := h'
  exact ⟨_,hf.mul hg,hf'.mul hg'⟩

omit [Zero X] [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Determined.sum {J : Type*} {S : Finset J} {W : J → Ω → ℝ}
    (h : ∀ j ∈ S, Determined N P A (W j)) :
    Determined N P A (fun ω => ∑ j ∈ S, W j ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Determined.const (N:=N) (P:=P) (A:=A) 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [Zero X] in
theorem Determined.indep (h : Determined N P A Y) (h' : Determined N P B Z)
    (hN : SatisfiesMecke N P μ) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : Disjoint A B) : IndepFun Y Z P := by
  obtain ⟨f,hf,hf'⟩ := h
  obtain ⟨g,hg,hg'⟩ := h'
  exact ((indepFun_restrict_noise hN ha hb (by rw [hd.inter_eq,measure_empty])).comp
    hf hg).congr hf' hg'

omit [Zero X] in
theorem determined_independent {J : Type*} {U : J → Set (Atom X)} {W : J → Ω → ℝ}
    (hN : SatisfiesMecke N P μ) (hu : ∀ j, MeasurableSet (U j))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hw : ∀ j, Determined N P (U j) (W j)) : iIndepFun W P := by
  choose f hm he using hw
  exact ((iIndepFun_restrict_noise hN U hu
    (fun i j hij => by rw [(hd hij).inter_eq,measure_empty])).comp f hm).congr he

end
end NonlinearEW.Ordered
