import NonlinearEW.FirstTest
import NonlinearEW.Rates

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

/-- With the density used in StablePAM, this is (α β^α/(2-α))^(1/α). -/
def fluctScale (α β : ℝ) := scale α (α * β ^ α)

theorem fluctScale_pos (hα : 1<α) (h₂ : α<2) (hβ : 0<β) : 0 < fluctScale α β :=
  scale_pos h₂ (mul_pos (by linarith) (Real.rpow_pos_of_pos hβ α))

namespace Data
variable (D : Data)

def linear (α β a : ℝ) (n : Env) (x : Space 2) : ℝ :=
  D.m.firstAverage D.o.terminal D.o.time α β a n x -
  D.n.firstAverage D.o.terminal D.o.time α β a n x

theorem linear_meas (N : Kernel Ω Profile.Z) [IsSFiniteKernel N] (α β a : ℝ) :
    Measurable (fun p : Space 2 × Ω => D.linear α β a (N p.2) p.1) :=
  (D.m.average_meas α β a _ D.o.terminal_meas N).sub
    (D.n.average_meas α β a _ D.o.terminal_meas N)

def term (r : Profile) (a : ℝ) : Profile.Z → ℝ :=
  markAmplitude (r.firstKernel D.o.terminal D.o.time) (Ioi a)

def posTerm (B : Test 2) (α a : ℝ) : Profile.Z → ℝ :=
  markAmplitude (B.amplitude α) (Ioi a)

theorem kernel_identity (hα : 1<α) (h₂ : α<2) (hβ : 0<β) (a : ℝ) (z : Profile.Z) :
    β * D.term D.m a z - β * D.term D.n a z =
    fluctScale α β * (posTerm D.o.asTest α a z - posTerm D.o.asTest.opposite α a z) := by
  have hs : noiseScale α * fluctScale α β = β :=
    ((div_eq_iff (fluctScale_pos hα h₂ hβ).ne').mp (normalized_coupling hα h₂ hβ)).symm
  have hj : D.m.firstKernel D.o.terminal D.o.time (z.1,z.2.1) -
      D.n.firstKernel D.o.terminal D.o.time (z.1,z.2.1) =
      D.o.asTest.val (z.1,z.2.1) := by
    unfold Profile.firstKernel Observation.asTest Observation.kernel
    dsimp only
    split_ifs with ht
    · rw [← sub_mul,D.evolution ht.1]
    · exact sub_zero _
  have hdiff : D.o.asTest.part (z.1,z.2.1) - D.o.asTest.opposite.part (z.1,z.2.1) =
      D.o.asTest.val (z.1,z.2.1) := by
    simp only [Test.part,Test.opposite]
    rcases le_total (D.o.asTest.val (z.1,z.2.1)) 0 with h|h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  simp only [term,posTerm,markAmplitude,Test.amplitude]
  rw [← mul_sub, ← sub_mul, hj, ← sub_mul, ← mul_sub, hdiff,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm (fluctScale α β), hs]

theorem integrate_terms {ν : Env}
    (hα : 1<α) (h₂ : α<2) (hβ : 0<β) (ha : 0<a)
    (hi : ∀ r ∈ ({D.m,D.n} : Set Profile),
      Integrable (r.integrand D.o.terminal D.o.time β a) (volume.prod ν))
    [SFinite ν]
    (hp : ∀ B ∈ ({D.o.asTest,D.o.asTest.opposite} : Set (Test 2)), Integrable (posTerm B α a) ν) :
    β * (∫ z, D.term D.m a z ∂ν) - β * (∫ z, D.term D.n a z ∂ν) =
    fluctScale α β * ((∫ z, posTerm D.o.asTest α a z ∂ν) -
      (∫ z, posTerm D.o.asTest.opposite α a z ∂ν)) := by
  have hint (r : Profile) (hr : r ∈ ({D.m,D.n} : Set Profile)) : Integrable (fun z => β * D.term r a z) ν :=
    (hi r hr).integral_prod_right.congr (ae_of_all _ (fun z =>
      r.spatial_integral D.o.terminal D.o.time hβ.le ha z))
  rw [← integral_const_mul, ← integral_const_mul β, ← integral_sub (hint D.m (by simp)) (hint D.n (by simp)),
    ← integral_sub (hp _ (mem_insert _ _)) (hp D.o.asTest.opposite (by simp)), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (D.kernel_identity hα h₂ hβ a))


/-- Signed stochastic Fubini for the first term. The two positive parts
of the stable test refer to the same realization of the environment. -/
theorem linear_integral (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h₂ : α<2) (hβ : 0<β) (ha : 0<a) :
    ∀ᵐ ω ∂P, Integrable (D.linear α β a (N ω)) ∧
    ∫ x, D.linear α β a (N ω) x = fluctScale α β * signedCut D.o.asTest α N a ω := by
  have hi (r : Profile) := r.integrand_int D.o.terminal_meas D.o.terminal_int
    D.o.pos hα hβ.le ha
  have hi' (r : Profile) := campbell_prod hN
    (r.integrand_meas _ _ _ _ D.o.terminal_meas) (hi r)
  have hp (B : Test 2) := integrable_markAmplitude (B.amplitude_int α)
    (integrable_mark_above hα ha)
  have hp' (B : Test 2) := ae_integrable_deterministic hN
    (measurable_markAmplitude (B.amplitude_meas α) measurableSet_Ioi) (hp B)
  have hF (r : Profile) := r.average hN hα hβ.le ha D.o.pos D.o.terminal_meas D.o.terminal_int
  have hbase := D.integrate_terms hα h₂ hβ ha (fun r _ => hi r) (fun B _ => hp B)
  filter_upwards [hF D.m,hF D.n,hi' D.m,hi' D.n,hp' D.o.asTest,hp' D.o.asTest.opposite]
    with ω hm hn im ineg ip iminus
  have hω := D.integrate_terms (ν:=N ω) hα h₂ hβ ha
    (by simp only [forall_mem_insert, forall_mem_singleton]; exact ⟨im,ineg⟩)
    (by simp only [forall_mem_insert, forall_mem_singleton]; exact ⟨ip,iminus⟩)
  refine ⟨hm.1.sub hn.1, ?_⟩
  unfold linear
  rw [integral_sub hm.1 hn.1,hm.2,hn.2]
  simp only [signedCut,cut,Pi.sub_apply,detMarkIntegral,compInt]
  unfold posTerm term at hbase hω
  linear_combination hω - hbase

end Data
end White
end NonlinearEW
