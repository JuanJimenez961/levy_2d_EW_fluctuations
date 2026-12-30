import NonlinearEW.OrderedHilbert

/-!
# Square-integrable series of ordered integrals

All strictly positive levels are centered. The deterministic sum of
squared kernel norms characterizes convergence in L² and gives the exact
second moment of the resulting centered sum.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}

theorem integralL2_covariance (hN : SatisfiesMecke N P μ)
    (f g : Lp ℝ 2 (simplex μ k t)) :
    (∫ ω, integralL2 hN k t f ω * integralL2 hN k t g ω ∂P) =
      ∫ p, f p * g p ∂simplex μ k t := by
  rw [← inner_eq_integral,← inner_eq_integral,LinearIsometry.inner_map_map]

theorem integralL2_centered (hN : SatisfiesMecke N P μ)
    (f : Lp ℝ 2 (simplex μ (k+1) t)) :
    (∫ ω, integralL2 hN (k+1) t f ω ∂P) = 0 := by
  have h₀ : Domain (simplex μ 0 t) (fun _ => (1:ℝ)) := by
    rw [simplex_zero]
    exact ⟨measurable_const,integrable_const _,memLp_const _⟩
  have h := integralL2_orthogonal hN (Nat.succ_ne_zero k) f (h₀.lp.toLp _)
  rw [inner_eq_integral] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [integralL2_ae hN h₀] with ω hw
  rw [hw,I_zero,mul_one]

theorem family (hN : SatisfiesMecke N P μ) (t : ℝ) :
    OrthogonalFamily ℝ (fun k => Lp ℝ 2 (simplex μ k t)) (fun k => integralL2 hN k t) :=
  fun _ _ hne => integralL2_orthogonal hN hne

theorem positive_family (hN : SatisfiesMecke N P μ) (t : ℝ) :
    OrthogonalFamily ℝ (fun k => Lp ℝ 2 (simplex μ (k+1) t))
      (fun k => integralL2 hN (k+1) t) :=
  (family hN t).comp Nat.succ_injective

section
variable {A : Type*} [MeasurableSpace A] {ν : Measure A}

theorem norm_sq_eq (f : Lp ℝ 2 ν) :
    ‖f‖ ^ 2 = ∫ a, (f a)^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,inner_eq_integral]
  simp only [sq]

end

abbrev Orders (μ : Measure (Atom X)) (t : ℝ) := ∀ k, Lp ℝ 2 (simplex μ (k+1) t)

/-- Deterministic squared mass at level k+1. -/
def energy (f : Orders μ t) (k : ℕ) := ∫ p, (f k p)^2 ∂simplex μ (k+1) t

def series (hN : SatisfiesMecke N P μ) (f : Orders μ t) : Lp ℝ 2 P :=
  ∑' k, integralL2 hN (k+1) t (f k)

theorem summable_iff (hN : SatisfiesMecke N P μ) (f : Orders μ t) :
    (Summable fun k => integralL2 hN (k+1) t (f k)) ↔ Summable (energy f) := by
  rw [(positive_family hN t).summable_iff_norm_sq_summable]
  simp only [norm_sq_eq]
  rfl

theorem hasSum_series (hN : SatisfiesMecke N P μ) {f : Orders μ t} (hs : Summable (energy f)) :
    HasSum (fun k => integralL2 hN (k+1) t (f k)) (series hN f) :=
  ((summable_iff hN f).mpr hs).hasSum

theorem finite_energy (hN : SatisfiesMecke N P μ) (f : Orders μ t) (U : Finset ℕ) :
    ‖∑ k ∈ U, integralL2 hN (k+1) t (f k)‖ ^ 2 = ∑ k ∈ U, energy f k := by
  rw [(positive_family hN t).norm_sum]
  simp only [energy,norm_sq_eq]

theorem series_energy (hN : SatisfiesMecke N P μ) {f : Orders μ t}
    (hs : Summable (energy f)) :
    (∫ ω, (series hN f ω)^2 ∂P) = ∑' k, energy f k := by
  rw [← norm_sq_eq]
  exact tendsto_nhds_unique_of_forall
    ((hasSum_series hN hs).tendsto_sum_nat.norm.pow 2) hs.hasSum.tendsto_sum_nat
    (fun n => finite_energy hN f (Finset.range n))

theorem series_centered (hN : SatisfiesMecke N P μ) {f : Orders μ t}
    (hs : Summable (energy f)) : (∫ ω, series hN f ω ∂P) = 0 := by
  have h₀ : Domain (simplex μ 0 t) (fun _ => (1:ℝ)) := by
    rw [simplex_zero]
    exact ⟨measurable_const,integrable_const _,memLp_const _⟩
  let c := integralL2 hN 0 t (h₀.lp.toLp _)
  have he : ⟪series hN f,c⟫ = 0 := by
    refine tendsto_nhds_unique_of_forall
      ((hasSum_series hN hs).tendsto_sum_nat.inner (tendsto_const_nhds (x:=c)))
      tendsto_const_nhds ?_
    intro n
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => integralL2_orthogonal hN (Nat.succ_ne_zero i) (f i) _
  rw [inner_eq_integral] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [integralL2_ae hN h₀] with ω hw
  change _ = _ * integralL2 hN 0 t (h₀.lp.toLp _) ω
  rw [hw,I_zero,mul_one]

end NonlinearEW.Ordered
