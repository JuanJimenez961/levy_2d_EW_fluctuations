import NonlinearEW.PositiveLimit

/-! Joint tests of the stable input and the solution. Cost and variance of the order-one term. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledLaw
open NonlinearEW.Positive NonlinearEW.Positive.Normal

variable {ι : Type*} [Fintype ι] {d : ι → Flat.Probe} {c : ι → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N] {X Y R S : Ω → ℝ}
  {t G H U V T H' U' V' α β κ E D L K κ₀ A q ρ : ℝ} {x : Mesh q A D E}
  {B F : ℝ × Plane → ℝ}

lemma sum_endpoint (h : Endpoint T B H V) (h' : Endpoint T F H' V') :
    Endpoint T (fun p => B p + F p) (H+H') (V+V') := by
  refine ⟨h.meas.add h'.meas,fun p hp => by simp [h.support p hp,h'.support p hp],
    fun p => (norm_add_le ..).trans (add_le_add (h.size p) (h'.size p)),
    fun s => (h.int s).add (h'.int s),fun s => ?_⟩
  refine (integral_mono ((h.int s).add (h'.int s)).norm
    ((h.int s).norm.add (h'.int s).norm) (fun _ => norm_add_le ..)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h.int s).norm (h'.int s).norm]
  exact add_le_add (h.mass s) (h'.mass s)

def weight (M τ b : ℝ) := M^τ * Real.exp (-(2*b))

lemma order_one (hk : 0 < κ) (ht : 0 < t) (M b : ℝ) :
    coefficient 1 κ M t b = weight M t b := by
  simp [coefficient,totalMass,strictMass,zParam,weight]
  field_simp

lemma weight_limit (M Q : ℝ) (hM : 0 < M) :
    Tendsto (fun τ => weight M τ (Q * smallScale τ)) (𝓝[>] 0) (𝓝 1) := by
  have hf := (Real.continuousAt_const_rpow (b:=0) hM.ne').tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [Function.comp_def,weight,Real.rpow_zero, mul_zero,neg_zero,Real.exp_zero,mul_one] using!
    hf.mul ((Real.continuous_exp.tendsto _).comp (((smallScale_tendsto.const_mul Q).const_mul 2).neg))

lemma root_difference {a b e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : |a-b| ≤ e^2) :
    |Real.sqrt a - Real.sqrt b| ≤ e := by
  rcases le_total 0 b with hb|hb
  · exact sqrt_comparison ha hb he h
  rw [Real.sqrt_eq_zero_of_nonpos hb,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨he, (le_trans (show a ≤ a-b by linarith) (le_abs_self _)).trans h⟩
def outputLoss (x : Mesh q A D E) (G ρ M T K κ₀ : ℝ) (d : ι → Flat.Probe)
    (c : ι → ℝ) (τ : ℝ) :=
  combinedBound (fun i => probeCost G ρ T D κ₀ (d i)) c * smallScale τ +
    x.dev G ρ M T K (sliceCap d c) * Real.sqrt (smallScale τ)

lemma obs_cost (r : Ready x α β κ L T G ρ K κ₀) (hN : SatisfiesMecke N P (intensity 2 α))
    (d : ι → Flat.Probe) (c : ι → ℝ) (ht : ∀ i, (d i).t ≤ T) :
    (∫ ω, |observed d c N α β ω -
      tunedSum hN r.setup (Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c).control
        r.tuned ω| ∂P) ≤ outputLoss x G ρ (β*L) T K κ₀ d c (2-α) := by
  have hB := (Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c).control
  have hu := observed_int d c hN r.alpha r.setup.upper r.setup.beta
  have hv := scaled_int hN r.setup hB r.tuned.region
  have hc := tuned_centered hN r.setup hB r.tuned
  have hp := (memLp_two_iff_integrable_sq hc.meas.aestronglyMeasurable).mpr hc.second
  have hw := integrable_abs_from_v ((scaled_L2 hN r.setup hB r.tuned.region).sub hp)
    (mul_pos (x.dev_pos ..) (Real.sqrt_pos_of_pos r.tuned.step))
    ((tuned_residual hN r.setup hB r.tuned).trans (r.tuned.dev_sq hB.energy))
  refine le_trans ?_ (add_le_add (observed_error r hN d c ht) hw)
  refine le_trans ?_ (integral_add (hu.sub hv).abs (hv.sub hc.int).abs).le
  exact integral_mono (hu.sub hc.int).abs ((hu.sub hv).abs.add (hv.sub hc.int).abs)
    (fun ω => abs_sub_le _ _ _)

lemma sum_cost {a b : ℝ} {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hX : Integrable X P) (hY : Integrable Y P) (hR : Integrable R P) (hS : Integrable S P)
    (hx : (∫ ω, |X ω - R ω| ∂P) ≤ a) (hy : (∫ ω, |S ω - Y ω| ∂P) ≤ b) :
    |(∫ ω, f (X ω + Y ω) ∂P) - (∫ ω, f (R ω + S ω) ∂P)| ≤ a + b := by
  refine (lip_diff (hX.add hY) (hR.add hS) hf).trans (le_trans ?_ (add_le_add hx hy))
  refine le_trans ?_ (integral_add (hX.sub hR).abs (hS.sub hY).abs).le
  refine integral_mono ((hX.add hY).sub (hR.add hS)).abs
    ((hX.sub hR).abs.add (hS.sub hY).abs) (fun ω => ?_)
  change |X ω + Y ω - (R ω + S ω)| ≤ |X ω - R ω| + |S ω - Y ω|
  rw [show X ω + Y ω - (R ω + S ω) = (X ω-R ω)-(S ω-Y ω) by ring]
  exact abs_sub _ _

end NonlinearEW.CoupledLaw
