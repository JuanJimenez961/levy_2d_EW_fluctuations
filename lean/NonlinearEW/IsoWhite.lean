import NonlinearEW.IsoFuture

/-! Existence of filtered Gaussian white noise and the associated integration rule. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

namespace Family

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Family (H d) P) [P.IsComplete]

def noise : Noise d P := Noise.noJumps d P f.filtration

def isonormal : f.noise.Isonormal where
  W := f.W.toLinearMap
  law := f.gaussian
  past s x hs := (f.adapted s x hs).aestronglyMeasurable
  future _ x hs _ hz := f.future x hs hz

end Family

def index (d : ℕ) : Set (H d) := (exists_hilbertBasis ℝ (H d)).choose

def basis (d : ℕ) : HilbertBasis (index d) ℝ (H d) :=
  (exists_hilbertBasis ℝ (H d)).choose_spec.choose

abbrev Ω (d : ℕ) := Sample (index d)

abbrev probability (d : ℕ) : Measure (Ω d) := law (index d)

def space (d : ℕ) : Noise d (probability d) := (fromBasis (basis d)).noise

/-- A filtered Gaussian white noise on a completed product space. The Hilbert
basis is chosen once in each dimension, before choosing any times or tests. -/
def W (d : ℕ) : (space d).Isonormal := (fromBasis (basis d)).isonormal

def white (d : ℕ) : (space d).GaussianWhite := (W d).toGaussianWhite

/-- This construction integrates all predictable inputs of finite energy. -/
theorem existence (d : ℕ) : Nonempty ((space d).Isonormal) ∧
    Nonempty ((space d).GaussianWhite) := ⟨⟨W d⟩,⟨white d⟩⟩

end NonlinearEW.Canonical
