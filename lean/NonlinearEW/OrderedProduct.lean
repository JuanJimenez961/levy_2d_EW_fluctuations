import NonlinearEW.OrderedSquare
import NonlinearEW.OrderedSeries

/-!
# The product of ordered L² integrals on consecutive intervals

Support truncation preserves both time intervals. The integral of each
truncated concatenation is a product almost surely. Passing to the limit
only requires convergence in probability.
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

theorem product_tendsto {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop f₀) (hg : TendstoInMeasure P g atTop g₀)
    (hm : ∀ i, Measurable (f i)) (hn : ∀ i, Measurable (g i)) :
    TendstoInMeasure P (fun i ω => f i ω * g i ω) atTop (fun ω => f₀ ω * g₀ ω) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun i =>
    ((hm i).mul (hn i)).aestronglyMeasurable)).mpr ?_
  intro a ha
  obtain ⟨b,hb,ht⟩ := (hf.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨c,hc,ht'⟩ := (hg.comp (ha.comp hb).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨b ∘ c,hb.comp hc,?_⟩
  filter_upwards [ht,ht'] with ω hω hω'
  exact (hω.comp hc.tendsto_atTop).mul hω'

theorem Square.mean (hF : Square (simplex μ (k+1) t) F) (hN : SatisfiesMecke N P μ) :
    (∫ ω, hF.variableL2 hN ω ∂P) = 0 :=
  integralL2_centered hN _

theorem Square.domain_limit (hF : Square (simplex μ k t) F) (hN : SatisfiesMecke N P μ)
    {g : ℕ → Path X → ℝ} (hg : ∀ i, Domain (simplex μ k t) (g i))
    (h₀ : ∀ i p, g i p = F p ∨ g i p = 0) (he : ∀ p, ∀ᶠ i in atTop, g i p = F p) :
    TendstoInMeasure P (fun i ω => I μ k t (g i) (N ω)) atTop (hF.variableL2 hN) := by
  have hi := (integralL2 hN k t).continuous.continuousAt.tendsto.comp
    (hF.tendsto (fun i => (hg i).square) h₀ he)
  exact (tendstoInMeasure_of_tendsto_Lp hi).congr
    (fun i => integralL2_ae hN (hg i)) EventuallyEq.rfl

theorem Square.span_limit (hF : Square (simplex μ k t) F) (hN : SatisfiesMecke N P μ) :
    TendstoInMeasure P (fun i ω => I μ k t (spanCut (simplex μ k t) F i) (N ω))
      atTop (hF.variableL2 hN) :=
  hF.domain_limit hN (spanCut_domain hF.meas hF.lp) spanCut_choice spanCut_eventually

theorem Square.product (hF : Square (simplex μ k t) F) (hG : Square (simplex μ l s) G)
    (hN : SatisfiesMecke N P μ) (h : Inside k (future s) F) (h' : Inside l (past s) G)
    (hst : s ≤ t) :
    ⇑((hF.concat hG h h' hst).variableL2 hN) =ᵐ[P]
      fun ω => hF.variableL2 hN ω * hG.variableL2 hN ω := by
  let ν := simplex μ k t
  let ξ := simplex μ l s
  let H i := Ordered.concat k (spanCut ν F i) (spanCut ξ G i)
  have hH (i : ℕ) : Domain (simplex μ (k+l) t) (H i) :=
    (spanCut_domain hF.meas hF.lp i).concat (spanCut_domain hG.meas hG.lp i)
      (h.span ν i) (h'.span ξ i) hst
  have hh : ∀ i p, H i p = Ordered.concat k F G p ∨ H i p = 0 := by
    intro i p
    rcases spanCut_choice (ν:=ν) (f:=F) i (front k p) with e | e <;>
      rcases spanCut_choice (ν:=ξ) (f:=G) i (back k p) with e' | e' <;>
        simp [H,Ordered.concat,e,e']
  have he : ∀ p, ∀ᶠ i in atTop, H i p = Ordered.concat k F G p := by
    intro p
    filter_upwards [spanCut_eventually (ν:=ν) (f:=F) (front k p),
        spanCut_eventually (ν:=ξ) (f:=G) (back k p)] with i hi hi'
    simp only [H,Ordered.concat,hi,hi']
  have hm := product_tendsto (hF.span_limit hN) (hG.span_limit hN)
    (fun i => (measurable_I (spanCut_domain hF.meas hF.lp i).meas).comp N.measurable)
    (fun i => (measurable_I (spanCut_domain hG.meas hG.lp i).meas).comp N.measurable)
  have hi := (hF.concat hG h h' hst).domain_limit hN hH hh he
  exact tendstoInMeasure_ae_unique
    (hi.congr (fun i => I_concat_ae hN (h.span ν i) (h'.span ξ i) hst) EventuallyEq.rfl) hm

end NonlinearEW.Ordered
