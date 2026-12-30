import NonlinearEW.FlatSmall
import NonlinearEW.CutoffBand
import StablePAM.Comparison.CovarianceMecke

/-!
# Normalized first and second terms on a finite band

The lower and upper levels `a`, `b` are in the original Poisson coordinates.
The choice `b = M * Stein.cutoff α` retains all normalized marks up to `M`.
The ordered kernel takes the later point first. Its two integrals are
compensated separately.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

def mark (α a b : ℝ) : ℝ → ℝ :=
  (Ioc a b).indicator fun z => noiseScale α * z

def q (α a b : ℝ) : Z → ℝ := Stein.product D.phi (mark α a b)

def single (α : ℝ) (f : Z → ℝ) (n : Env) :=
  compInt (fun z _ => f z) (intensity 2 α) n

def J (α a b : ℝ) := single α (q D α a b)

def K (α β a b : ℝ) (z y : Z) :=
  q D α a b z * (link heat (weight β a b) 0 (z.1,z.2.1) y).toReal

def innerJump (α : ℝ) (L : Z → Z → ℝ) (z : Z) (n : Env) :=
  single α (L z) (finitize (intensity 2 α) n)

def double (α : ℝ) (L : Z → Z → ℝ) :=
  compInt (innerJump α L) (intensity 2 α)

def R (α β a b : ℝ) := double α (K D α β a b)

/-- The normalized observable of the two-sided truncated PAM. -/
def Y (N : Kernel Ω Z) (α β a b : ℝ) (ω : Ω) :=
  (∫ x, D.h x * (flat.bandAt N α β a b (D.t,x) ω - 1)) / fluctScale α β

lemma mark_meas (α a b : ℝ) : Measurable (mark α a b) :=
  (measurable_const.mul measurable_id).indicator measurableSet_Ioc

lemma mark_nn (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (b z : ℝ) :
    0 ≤ mark α a b z := by
  unfold mark
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz]
    exact mul_nonneg (noiseScale_pos hα h₂).le (ha.trans hz.1.le)
  · rw [indicator_of_notMem hz]

lemma mark_enorm (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (b z : ℝ) :
    ‖mark α a b z‖ₑ = weight (noiseScale α) a b z := by
  rw [Real.eNorm_eq_ofReal (mark_nn hα h₂ ha b z)]
  unfold weight mark
  by_cases hz : z ∈ Ioc a b <;> simp [hz]

lemma mark_weight (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a) (b z : ℝ) :
    (weight β a b z).toReal = fluctScale α β * mark α a b z := by
  unfold weight mark
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz,indicator_of_mem hz,ENNReal.toReal_ofReal
      (mul_nonneg hβ.le (ha.trans hz.1.le)),← mul_assoc,mul_comm (fluctScale α β),
      ← show β / fluctScale α β = noiseScale α from normalized_coupling hα h₂ hβ,div_mul_cancel₀ _ (fluctScale_pos hα h₂ hβ).ne']
  · simp [hz]

lemma mark_int (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (mark α a b) (levyMeasure α) := by
  refine ⟨(mark_meas α a b).aestronglyMeasurable,?_⟩
  change (∫⁻ z, ‖mark α a b z‖ₑ ∂levyMeasure α) < ∞
  simp_rw [mark_enorm hα h₂ ha.le,lintegral_weight hα (noiseScale_pos hα h₂).le ha hb]
  exact ENNReal.ofReal_lt_top

lemma phi_meas : Measurable D.phi := D.kernel ▸ D.data.o.asTest.meas
lemma phi_int : Integrable D.phi := D.kernel ▸ D.data.o.asTest.int
lemma phi_sq : Integrable (fun r => D.phi r ^ 2) := D.kernel ▸ D.data.o.asTest.sq

lemma q_meas (α a b : ℝ) : Measurable (q D α a b) :=
  ((phi_meas D).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((mark_meas α a b).comp measurable_snd.snd)

lemma q_int (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (q D α a b) (intensity 2 α) :=
  (Stein.separated (phi_int D) (mark_int hα h₂ ha hb)).1

lemma single_meas (α : ℝ) {f : Z → ℝ} (hf : Measurable f) :
    Measurable fun ω => single α f (N ω) :=
  measurable_compInt_kernel N (G:=fun z _ => f z) (hf.comp measurable_fst)

lemma J_meas (α a b : ℝ) : Measurable fun ω => J D α a b (N ω) :=
  single_meas α (q_meas D α a b)

lemma K_meas (α β a b : ℝ) : Measurable (uncurry (K D α β a b)) :=
  ((q_meas D α a b).comp measurable_fst).mul
    ((measurable_link (X:=Space 2) heat _ 0 measurable_heat (measurable_weight β a b)).comp
      ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)).ennreal_toReal

lemma K_before (α β a b : ℝ) (z y : Z) (h : z.1 ≤ y.1) : K D α β a b z y = 0 := by
  simp [K,link,not_lt.mpr h]

lemma inner_meas (α : ℝ) {L : Z → Z → ℝ} (hm : Measurable (uncurry L)) :
    Measurable (uncurry (innerJump α L)) := by
  let κ : Kernel (Z × Env) Z := (finitize (intensity 2 α)).comap (Prod.snd : Z × Env → Env) measurable_snd
  have h : Measurable (uncurry (fun u : Z × Env => L u.1)) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right (κ:=κ)).measurable.sub
    (h.stronglyMeasurable.integral_kernel_prod_right (κ:=Kernel.const _ (intensity 2 α))).measurable

lemma double_meas (α : ℝ) {L : Z → Z → ℝ} (hm : Measurable (uncurry L)) :
    Measurable fun ω => double α L (N ω) :=
  measurable_compInt_kernel N (inner_meas α hm)

lemma R_meas (α β a b : ℝ) : Measurable fun ω => R D α β a b (N ω) :=
  double_meas α (K_meas D α β a b)

lemma Y_meas (α β a b : ℝ) : Measurable (Y D N α β a b) := by
  have h := (flat.bandAt_meas (N:=N) (α:=α) (β:=β) (b:=a) (L:=b)).comp
    (show Measurable (fun v : Ω × Space 2 => ((D.t,v.2),v.1)) by fun_prop)
  exact (((D.measurable.comp measurable_snd).mul (h.sub_const 1)).stronglyMeasurable.integral_prod_right').measurable.div_const _

end NonlinearEW.Sharp
