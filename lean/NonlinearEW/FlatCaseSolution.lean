import NonlinearEW.ConfigComplete
import NonlinearEW.CanonicalEW
import NonlinearEW.EWWithBasis

/-! The planar equation on a constructed probability space, with all jumps compensated. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.FlatCase

open NonlinearEW.White

abbrev Ω (α : ℝ) := Configuration.Sample (intensity 2 α)
abbrev P (α : ℝ) : Measure (Ω α) := Configuration.probability (intensity 2 α)
abbrev N (α : ℝ) : Kernel (Ω α) Profile.Z := Configuration.process (intensity 2 α)

theorem poisson (α : ℝ) : SatisfiesMecke (N α) (P α) (intensity 2 α) :=
  Configuration.mecke _

def ξ {α : ℝ} (ha : 1 < α) (hb : α < 2) : Noise 2 (P α) :=
  Transport.basis (poisson α) ha hb

def u (α β : ℝ) (t : ℝ≥0) (x : Space 2) (ω : Ω α) :=
  predictableSolution α β (N α) (t,ω) x

def observed (α β : ℝ) (D : Flat.Probe) (ω : Ω α) :=
  (∫ x, D.h x * (u α β ⟨D.t,D.ht.le⟩ x ω - 1)) / (α * β ^ α / (2-α)) ^ α⁻¹

variable {α β : ℝ} (ha : 1 < α) (hb : α < 2) (hβ : 0 < β)

theorem adapted (α β : ℝ) :
    Measurable[(positiveNoiseFiltration (N α)).predictable.prod inferInstance]
      (fun v : (ℝ≥0 × Ω α) × Space 2 => u α β v.1.1 v.2 v.1.2) :=
  measurable_predictableSolution _ _ _

theorem nonnegative (α β : ℝ) (t : ℝ≥0) (x : Space 2) (ω : Ω α) : 0 ≤ u α β t x ω :=
  uStar_nonneg _ _ _ _

include ha hb hβ

theorem mild (t : ℝ≥0) (x : Space 2) :
    (ξ ha hb).DaniellIntegrable (Transport.integrand α β (N α) (t,x)) ∧
    (ξ ha hb).Extension (Transport.integrand α β (N α) (t,x))
      (fun ω => u α β t x ω - 1) :=
  Transport.mild_daniell (poisson α) ha hb (by norm_num; linarith) hβ.le t x

theorem initial (x : Space 2) : ∀ᵐ ω ∂P α, u α β 0 x ω = 1 := by
  have hI := (mild ha hb hβ 0 x).2
  have hp : (ξ ha hb).Predictable (Transport.integrand α β (N α) ((0:ℝ≥0),x)) :=
    Transport.integrand_pred (poisson α) ha hb β _
  have he : Transport.integrand α β (N α) ((0:ℝ≥0),x) = 0 := by
    funext v
    simp [Transport.integrand,Transport.heatFactor]
  rw [he] at hI hp
  have hu := hI.unique ((Noise.extension_iff_integral hp).mpr (ξ ha hb).isIntegral_zero) hp
  filter_upwards [hu] with ω hω
  exact sub_eq_zero.mp hω

theorem mass (t : ℝ≥0) (x : Space 2) :
    Integrable (u α β t x) (P α) ∧ (∫ ω, u α β t x ω ∂P α) = 1 := by
  have he : Profile.flat.full (N α) α β (t,x) =ᵐ[P α] u α β t x :=
    ((Flat.flat_mild (poisson α) ha hb hβ.le).2 t x).1
  refine ⟨(Profile.flat.full_int (poisson α) ha hβ.le t.2).congr he,?_⟩
  rw [← integral_congr_ae he, Profile.flat.full_mean (poisson α) ha hb hβ.le t.2]
  simp [Profile.real,Profile.flat]

end NonlinearEW.FlatCase
