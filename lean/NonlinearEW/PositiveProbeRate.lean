import NonlinearEW.PositiveScaleCost

/-!
# The summed first-moment error for finitely many observation times
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}


structure Ready (x : Mesh q A D E) (α β κ L T G ρ K c₀ : ℝ) : Prop where
  setup : Setup α β κ L (x.margin (2-α))
  tuned : Tuned x G ρ (β*L) T K c₀ κ (2-α)
  cap : minimumCap T G ≤ β*L
  scale : G*(2-α) ≤ 1 ∧ scaleCost c₀ D * smallScale (2-α) ≤ 1

theorem Ready.data (r : Ready x α β κ L T G ρ K c₀)
    (d : Flat.Probe) (ht : d.t ≤ T) : Ordered.AdmissibleData α β L d.t T κ G :=
  prepare_data r.setup r.tuned.region r.cap d.ht ht

def probeCost (G ρ T D c₀ : ℝ) (d : Flat.Probe) :=
  2 * (probeMass d * testConstant T) +
    scaleCost c₀ D * absLevel T G ρ (d.bound * probeMass d)

theorem fluctuation_int (d : Flat.Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hb : 0 < β) :
    Integrable (d.fluctuation N α β) P := by
  rw [← d.normalization]
  exact d.data.normalized_int hN ha ha' hb.le

theorem fluctuation_meas (d : Flat.Probe) (N : Kernel Ω (Atom Plane)) [IsSFiniteKernel N] (α β : ℝ) :
    Measurable (d.fluctuation N α β) := by
  rw [← d.normalization]
  exact d.data.normalized_meas

theorem probe_rate (r : Ready x α β κ L T G ρ K c₀)
    (hN : SatisfiesMecke N P (intensity 2 α)) (d : Flat.Probe) (ht : d.t ≤ T) :
    (∫ ω, |d.fluctuation N α β ω -
      scaled hN r.setup (probe_endpoint d ht).control r.tuned.region ω| ∂P) ≤
      probeCost G ρ T D c₀ d * smallScale (2-α) := by
  have w := r.tuned.region
  have h := r.setup
  have hw := r.data d ht
  have he := h.scale_bound w x.d r.tuned.lower r.tuned.power r.tuned.log r.scale
  have hu := (mul_le_mul_of_nonneg_right w.bound h.tau.le).trans r.scale.1
  have hx := d.data.observation_int hN hw.alpha h.upper h.beta.le
  have hy := (Lp.memLp (unrestricted hN h (probe_endpoint d ht).control w)).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hc := probe_cost hN h w d hw
  have hA := (probe_endpoint d ht).mass_nn
  have hh := rescale_l1 hx hy (show scaleRatio κ α β =
      Real.sqrt (κ*(2-α)) / White.fluctScale α β from rfl)
    (Real.sqrt_pos_of_pos (mul_pos w.lambda h.tau)) he.1 he.2 hc
    (scale_first w.horizon hA w.lambda h.tau hu)
    (scaled_abs hN h (probe_endpoint d ht).control w)
  rw [← d.normalization]
  refine hh.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (smallScale_ge h.tau.le r.tuned.log)
    (mul_nonneg hA (testConstant_pos w.horizon).le)
  unfold probeCost
  linarith

omit [IsProbabilityMeasure P] in
theorem sum_l1 {X Y : ι → Ω → ℝ} (hx : ∀ i, Integrable (X i) P)
    (hy : ∀ i, Integrable (Y i) P) {F : ι → ℝ} {a : ℝ}
    (h : ∀ i, (∫ ω, |X i ω - Y i ω| ∂P) ≤ F i * a) (c : ι → ℝ) :
    (∫ ω, |(∑ i, c i * X i ω) - ∑ i, c i * Y i ω| ∂P) ≤ combinedBound F c * a := by
  have hi := fun i => ((hx i).sub (hy i)).abs.const_mul |c i|
  have hu := (integrable_finsetSum univ fun i _ => (hx i).const_mul (c i)).sub
    (integrable_finsetSum univ fun i _ => (hy i).const_mul (c i))
  refine (integral_mono hu.abs (integrable_finsetSum univ fun i _ => hi i) ?_).trans ?_
  · intro ω
    simp only [Pi.sub_apply,← Finset.sum_sub_distrib,← mul_sub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul ..)
  · rw [integral_finsetSum univ (fun i _ => hi i),combinedBound,Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

def observed (d : ι → Flat.Probe) (c : ι → ℝ) (N : Kernel Ω (Atom Plane))
    (α β : ℝ) (ω : Ω) := ∑ i, c i * (d i).fluctuation N α β ω

theorem observed_int (d : ι → Flat.Probe) (c : ι → ℝ)
    (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (ha' : α < 2) (hb : 0 < β) :
    Integrable (observed d c N α β) P :=
  integrable_finsetSum univ fun i _ => (fluctuation_int (d i) hN ha ha' hb).const_mul _

theorem observed_meas (d : ι → Flat.Probe) (c : ι → ℝ) (N : Kernel Ω (Atom Plane)) [IsSFiniteKernel N]
    (α β : ℝ) : Measurable (observed d c N α β) :=
  Finset.measurable_fun_sum univ fun i _ => (fluctuation_meas (d i) N α β).const_mul _

theorem observed_error (r : Ready x α β κ L T G ρ K c₀)
    (hN : SatisfiesMecke N P (intensity 2 α)) (d : ι → Flat.Probe) (c : ι → ℝ)
    (ht : ∀ i, (d i).t ≤ T) :
    (∫ ω, |observed d c N α β ω -
      scaled hN r.setup (Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c).control
        r.tuned.region ω| ∂P) ≤
      combinedBound (fun i => probeCost G ρ T D c₀ (d i)) c * smallScale (2-α) := by
  have e := fun i => probe_endpoint (d i) (ht i)
  have hc := scaled_assembly hN r.setup r.tuned.region e c
  refine le_trans (le_of_eq ?_) (sum_l1
    (fun i => fluctuation_int (d i) hN (r.data _ (ht i)).alpha r.setup.upper r.setup.beta)
    (fun i => scaled_int hN r.setup (e i).control r.tuned.region)
    (fun i => probe_rate r hN (d i) (ht i)) c)
  exact integral_congr_ae (hc.mono fun ω he => congrArg (fun z => |observed d c N α β ω-z|) he)

end NonlinearEW.Positive
