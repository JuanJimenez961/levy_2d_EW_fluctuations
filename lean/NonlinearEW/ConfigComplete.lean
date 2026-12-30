import NonlinearEW.ConfigRaw

/-! A concrete Poisson random measure on a complete probability space for every σ-finite intensity. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Configuration

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {P : Measure A}
    {μ : Measure S} {N : Kernel A S}
variable [SigmaFinite μ] [IsProbabilityMeasure P]

def completed (μ : Measure S) [SigmaFinite μ] (Q : Measure (Measure S)) :
    Kernel (NullMeasurableSpace (Measure S) Q) S :=
  (count μ).comap (project Q) (measurable_project Q)

instance (Q : Measure (Measure S)) : IsSFiniteKernel (completed μ Q) := by
  unfold completed
  infer_instance

/-- The Mecke identity on the completed configuration space. There is
no measurability assumption on the test as a function of an arbitrary
measure. We use its measurability after evaluation at the kernel. -/
theorem complete_mecke (hN : SatisfiesMecke N P μ) :
    SatisfiesMecke (completed μ (P.map N)) (P.map N).completion μ := by
  constructor
  intro F hF _
  obtain ⟨G,hG,he⟩ := version (P.map N) hF
  have hv : ∀ᵐ m ∂P.map N, ∀ x, F x m = G (x,m) := by
    filter_upwards [he,samples hN] with m hm hm' x
    have hr : F x (count μ m) = G (x,m) := hm x
    rwa [hm'] at hr
  calc
    _ = ∫⁻ m, ∫⁻ x, G (x,m) ∂count μ m ∂P.map N := by
      refine forget_integral (P.map N) (first hG) ?_
      filter_upwards [he] with m hm
      exact lintegral_congr hm
    _ = ∫⁻ x, ∫⁻ m, G (x,m + Measure.dirac x) ∂P.map N ∂μ := raw hN hG
    _ = _ := by
      refine lintegral_congr_ae ?_
      filter_upwards [insertion hN hv] with x hx
      symm
      refine forget_integral (P.map N) (last hG x) ?_
      filter_upwards [hx,samples hN] with m hm hm'
      change F x (count μ m + Measure.dirac x) = _
      rw [hm']
      exact hm x

def distribution (μ : Measure S) [SigmaFinite μ] : Measure (Measure S) :=
   (seqConfigMeasure (sfiniteSeq μ)).map (seqConfigKernel S)

instance (μ : Measure S) [SigmaFinite μ] : IsProbabilityMeasure (distribution μ) :=
  ⟨by unfold distribution; rw [Measure.map_apply (seqConfigKernel S).measurable
         MeasurableSet.univ,preimage_univ,measure_univ]⟩

abbrev Sample (μ : Measure S) [SigmaFinite μ] := NullMeasurableSpace (Measure S) (distribution μ)

def probability (μ : Measure S) [SigmaFinite μ] : Measure (Sample μ) := (distribution μ).completion

instance : IsProbabilityMeasure (probability μ) := by
  constructor
  change distribution μ Set.univ = 1
  exact measure_univ

instance : (probability μ).IsComplete := by unfold probability; infer_instance

def process (μ : Measure S) [SigmaFinite μ] : Kernel (Sample μ) S :=
  completed μ (distribution μ)

instance : IsSFiniteKernel (process μ) := by unfold process; infer_instance

theorem mecke (μ : Measure S) [SigmaFinite μ] :
    SatisfiesMecke (process μ) (probability μ) μ :=
  complete_mecke (satisfiesMecke_sfiniteSeq μ)

end NonlinearEW.Configuration
