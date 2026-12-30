import NonlinearEW.OrderedSlice
import StablePAM.Solution.Version

/-!
# Ordered compensated Poisson integrals

The outer integral inserts the latest jump. An integral of order zero is a
constant. At higher orders the integrand is supported strictly before the
current time and reads only earlier jumps. Finitization makes every step
jointly measurable on the space of all measures. It has no effect on the
Poisson process almost surely.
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

abbrev Env (X : Type) [MeasurableSpace X] := Measure (Atom X)

/-- Pathwise ordered integral on the L¹ domain. -/
def I (μ : Measure (Atom X)) [SigmaFinite μ] : ℕ → ℝ → (Path X → ℝ) → Env X → ℝ
  | 0, _, F, _ => F 0
  | k+1, t, F, m => compInt (fun z n =>
      if z.1 < t then I μ k z.1 (slice F z) n else 0) μ (finitize μ m)

/-- The integrand in the last compensated integration. -/
def step (μ : Measure (Atom X)) [SigmaFinite μ] (k : ℕ) (t : ℝ) (F : Path X → ℝ)
    (z : Atom X) (m : Env X) : ℝ :=
  if z.1 < t then I μ k z.1 (slice F z) m else 0

@[simp] theorem I_zero (μ : Measure (Atom X)) [SigmaFinite μ] (t : ℝ)
    (F : Path X → ℝ) (m : Env X) : I μ 0 t F m = F 0 := rfl

theorem I_succ (μ : Measure (Atom X)) [SigmaFinite μ] (k : ℕ) (t : ℝ)
    (F : Path X → ℝ) (m : Env X) :
    I μ (k+1) t F m = compInt (step μ k t F) μ (finitize μ m) := rfl

theorem step_lt {z : Atom X} (hz : z.1 < t) (m : Env X) :
    step μ k t F z m = I μ k z.1 (slice F z) m := ite_eq_left hz

theorem step_not_lt {z : Atom X} (hz : ¬z.1 < t) (m : Env X) :
    step μ k t F z m = 0 := ite_eq_right hz

omit [IsSFiniteKernel N] in
theorem I_succ_ae (hN : SatisfiesMecke N P μ) (k : ℕ) (t : ℝ) (F : Path X → ℝ) :
    (fun ω => I μ (k+1) t F (N ω)) =ᵐ[P] fun ω => compInt (step μ k t F) μ (N ω) := by
  filter_upwards [ae_finitize_eq hN] with ω hw
  rw [I_succ,hw]

/-- Joint measurability for arbitrary external parameters. -/
theorem measurable_I_param {A : Type*} [MeasurableSpace A] (k : ℕ)
    {u : A → ℝ} {f : A → Path X → ℝ} {m : A → Env X}
    (hu : Measurable u) (hf : Measurable (uncurry f)) (hm : Measurable m) :
    Measurable fun a => I μ k (u a) (f a) (m a) := by
  induction k generalizing A with
  | zero => exact hf.comp (measurable_id.prodMk measurable_const)
  | succ k ih =>
    let κ := (finitize μ).comap m hm
    let g : A × Atom X → Path X → ℝ := fun v => slice (f v.1) v.2
    have hg : Measurable (uncurry g) :=
      hf.comp (measurable_fst.fst.prodMk (measurable_push measurable_fst.snd measurable_snd))
    have h := ih measurable_snd.fst hg (κ.measurable.comp measurable_fst)
    let H := fun a : A => fun z : Atom X => step μ k (u a) (f a) z (κ a)
    have hH : Measurable (uncurry H) :=
      Measurable.ite (measurableSet_lt measurable_snd.fst (hu.comp measurable_fst)) h measurable_const
    have h₁ := hH.stronglyMeasurable.integral_kernel_prod_right (κ:=κ)
    have h₂ := hH.stronglyMeasurable.integral_kernel_prod_right (κ:=Kernel.const A μ)
    exact h₁.measurable.sub h₂.measurable

theorem measurable_I (hF : Measurable F) : Measurable (I μ k t F) :=
  measurable_I_param k (u:=fun _ => t) (f:=fun _ => F) (m:=id)
    measurable_const (hF.comp measurable_snd) measurable_id

theorem measurable_step (hF : Measurable F) : Measurable (uncurry (step μ k t F)) := by
  let g : Atom X × Env X → Path X → ℝ := fun v => slice F v.1
  have hg : Measurable (uncurry g) :=
    hF.comp (measurable_push measurable_fst.fst measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_fst.fst measurable_const)
    (measurable_I_param k measurable_fst.fst hg measurable_snd) measurable_const

theorem I_past (k : ℕ) (F : Path X → ℝ) (m : Env X) {z : Atom X} (hz : t ≤ z.1) :
    I μ k t F (m + Measure.dirac z) = I μ k t F m := by
  induction k generalizing t F m with
  | zero => rfl
  | succ k ih =>
    obtain ⟨D,hD,he⟩ := finitize_add_dirac μ m z
    rw [I_succ,I_succ,he]
    rcases hD with rfl | rfl
    · rw [add_zero]
    let n := finitize μ m
    let H := step μ k t F
    have h (v : Atom X) : H v (n + Measure.dirac z) = H v n := by
      by_cases hv : v.1 < t
      · rw [show H = step μ k t F from rfl,step_lt hv,step_lt hv,ih _ _ (hv.le.trans hz)]
      · exact (step_not_lt hv _).trans (step_not_lt hv _).symm
    have hs (v : Atom X) (hv : v ∉ past t) : H v n = 0 := step_not_lt hv _
    change compInt H _ (n + Measure.dirac z) = compInt H _ n
    unfold compInt
    simp_rw [h]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=n+Measure.dirac z) hs,
      restrict_add_dirac_of_notMem (past_meas t) n (not_lt.mpr hz : z ∉ past t),
      setIntegral_eq_integral_of_forall_compl_eq_zero hs]

theorem predictable_step : IsPredictableFun (step μ k t F) := by
  intro v z m h
  by_cases hv : v.1 < t
  · rw [step_lt hv,step_lt hv,I_past _ _ _ h]
  · rw [step_not_lt hv,step_not_lt hv]

theorem I_zero_kernel (μ : Measure (Atom X)) [SigmaFinite μ] (k : ℕ) (t : ℝ) (m : Env X) :
    I μ k t 0 m = 0 := by
  induction k generalizing t m with
  | zero => rfl
  | succ k ih =>
    have h : step μ k t 0 = 0 := by
      funext z n
      change (if z.1 < t then I μ k z.1 0 n else 0) = 0
      simp [ih]
    rw [I_succ,h]
    simp [compInt]

theorem I_const_mul (μ : Measure (Atom X)) [SigmaFinite μ] (k : ℕ) (t : ℝ) (F : Path X → ℝ)
    (c : ℝ) (m : Env X) : I μ k t (fun p => c * F p) m = c * I μ k t F m := by
  induction k generalizing t F m with
  | zero => rfl
  | succ k ih =>
    have h (z : Atom X) (n : Env X) :
        step μ k t (fun p => c * F p) z n = c * step μ k t F z n := by
      by_cases hz : z.1 < t
      · rw [step_lt hz,step_lt hz]
        exact ih _ (slice F z) n
      · rw [step_not_lt hz,step_not_lt hz,mul_zero]
    rw [I_succ,I_succ]
    simp only [compInt,h,integral_const_mul,mul_sub]

end NonlinearEW.Ordered
