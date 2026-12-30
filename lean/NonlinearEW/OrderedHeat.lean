import NonlinearEW.OrderedLinear
import StablePAM.Moments.CenteredMoments

/-!
# Heat products on ordered jumps

The deterministic kernels include the initial profile, all intermediate
heat factors, and the final heat factor to the observation point.
Their L¹ masses are explicit by heat composition and ordered time
integration, including for the point-source profile.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- The heat product before passage to a real integrand. -/
def heatProduct (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    ℕ → ℝ × (Fin d → ℝ) → Path (Fin d → ℝ) → ℝ≥0∞
  | 0,q,_ => g q
  | n+1,q,p => link heat w s q (p 0) *
      heatProduct w s g n ((p 0).1,(p 0).2.1) (rest p)

def heatKernel (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (p : Path (Fin d → ℝ)) :=
  (heatProduct w s g n q p).toReal

/-- The actual nth compensated term for this kernel. -/
def term (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (m : Env (Fin d → ℝ)) :=
  I (intensity d α) n q.1 (heatKernel w s g n q) m

theorem measurable_heatProduct (hw : Measurable w) (hg : Measurable g) (s : ℝ) (n : ℕ) :
    Measurable (uncurry (heatProduct w s g n)) := by
  induction n with
  | zero => exact hg.comp measurable_fst
  | succ n ih =>
    have h : Measurable (fun a : (ℝ × (Fin d → ℝ)) × Path (Fin d → ℝ) => a.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact ((measurable_link heat w s measurable_heat hw).comp
      (measurable_fst.prodMk h)).mul (ih.comp
        ((h.fst.prodMk h.snd.fst).prodMk (measurable_rest.comp measurable_snd)))

theorem measurable_heatKernel (hw : Measurable w) (hg : Measurable g) (s : ℝ) (n : ℕ) :
    Measurable (uncurry (heatKernel w s g n)) :=
  (measurable_heatProduct hw hg s n).ennreal_toReal

theorem measurable_heatKernel_at (hw : Measurable w) (hg : Measurable g) (s : ℝ) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) : Measurable (heatKernel w s g n q) :=
  (measurable_heatKernel hw hg s n).comp (measurable_const.prodMk measurable_id)

theorem measurable_term (hw : Measurable w) (hg : Measurable g) (s α : ℝ) (n : ℕ) :
    Measurable (uncurry (term α w s g n)) := by
  let f := fun v : (ℝ × (Fin d → ℝ)) × Env (Fin d → ℝ) => heatKernel w s g n v.1
  have hf : Measurable (uncurry f) :=
    (measurable_heatKernel hw hg s n).comp (measurable_fst.fst.prodMk measurable_snd)
  exact measurable_I_param n measurable_fst.fst hf measurable_snd

theorem term_past (q : ℝ × (Fin d → ℝ)) (z : Atom (Fin d → ℝ)) (m : Env (Fin d → ℝ))
    (hz : q.1 ≤ z.1) :
    term α w s g n q (m + Measure.dirac z) = term α w s g n q m :=
  I_past _ _ _ hz

theorem heat_slice (q : ℝ × (Fin d → ℝ)) (z : Atom (Fin d → ℝ)) :
    slice (heatKernel w s g (n+1) q) z =
      fun p => (link heat w s q z).toReal * heatKernel w s g n (z.1,z.2.1) p := by
  funext p
  simp only [slice,heatKernel,heatProduct,NonlinearEW.Positive.push_zero,
    NonlinearEW.Positive.rest_push,ENNReal.toReal_mul]

theorem heat_step (α : ℝ) (q : ℝ × (Fin d → ℝ)) :
    step (intensity d α) n q.1 (heatKernel w s g (n+1) q) =
      fieldLink w s q (term α w s g n) := by
  funext z m
  by_cases hz : z.1 < q.1
  · rw [step_lt hz,heat_slice,I_const_mul]
    rfl
  · simp [step_not_lt hz,fieldLink,link,hz]

/-- The scalar factor from ordered time integration. -/
def timeMass (s c : ℝ) (n : ℕ) (t : ℝ) :=
  ENNReal.ofReal c ^ n * ENNReal.ofReal ((max (t-s) 0)^n / n.factorial)

lemma timeMass_finite (s c : ℝ) (n : ℕ) (t : ℝ) : timeMass s c n t ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

lemma timeMass_eq (hc : 0 ≤ c) (hst : s ≤ t) (n : ℕ) :
    timeMass s c n t = ENNReal.ofReal ((c*(t-s))^n / n.factorial) := by
  rw [timeMass,max_eq_left (sub_nonneg.mpr hst),← ENNReal.ofReal_pow hc,
    ← ENNReal.ofReal_mul (pow_nonneg hc n),mul_pow,mul_div_assoc]

lemma timeMass_mul (c : ℝ) (n : ℕ) (t : ℝ) :
    2^n * timeMass s c n t = timeMass s (2*c) n t := by
  rw [timeMass,timeMass,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    mul_pow,mul_assoc]

lemma link_mass (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) (r : ℝ) :
    (∫⁻ z, link heat w s q z * (timeMass s r n z.1 * g (z.1,z.2.1)) ∂intensity d α) =
      ENNReal.ofReal c * (ENNReal.ofReal r ^ n) *
        ENNReal.ofReal ((max (q.1-s) 0)^(n+1) / (n+1).factorial) * g q := by
  have h : Measurable (timeMass s r n) := by unfold timeMass; fun_prop
  rw [intensity,lintegral_link_mul heat w s g isTransitionDensity_heat hw hg q h,hm]
  simp only [timeMass,lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_Ioo_pow]
  ac_rfl

theorem heat_mass (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) :
    (∫⁻ p, heatProduct w s g n q p ∂simplex (intensity d α) n q.1) =
      timeMass s c n q.1 * g q := by
  induction n generalizing q with
  | zero => simp [heatProduct,timeMass]
  | succ n ih =>
    have h (q : ℝ × (Fin d → ℝ)) (j : ℕ) : Measurable (heatProduct w s g j q) :=
      (measurable_heatProduct hw hg.measurable s j).comp (measurable_const.prodMk measurable_id)
    rw [simplex_step _ _ (h q _),← lintegral_indicator
      (show MeasurableSet {z : Atom (Fin d → ℝ) | z.1 < q.1} from past_meas q.1)]
    refine Eq.trans ?_ ((link_mass hw hg hm n q c).trans ?_)
    · apply lintegral_congr
      intro z
      by_cases hz : z.1 < q.1
      · rw [indicator_of_mem (show z ∈ {u : Atom (Fin d → ℝ) | u.1 < q.1} from hz)]
        simp only [heatProduct,NonlinearEW.Positive.push_zero,NonlinearEW.Positive.rest_push]
        rw [lintegral_const_mul _ (h _ n),ih (z.1,z.2.1)]
      · rw [indicator_of_notMem (show z ∉ {u : Atom (Fin d → ℝ) | u.1 < q.1} from hz)]
        simp [link,hz]
    · rw [timeMass,pow_succ' (ENNReal.ofReal c)]

theorem heat_first (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) (hf : g q ≠ ∞) :
    (∫⁻ p, ‖heatKernel w s g n q p‖ₑ ∂simplex (intensity d α) n q.1) =
      timeMass s c n q.1 * g q := by
  have h := heat_mass hw hg hm n q
  refine Eq.trans (lintegral_congr_ae ?_) h
  have he : Measurable (heatProduct w s g n q) :=
    (measurable_heatProduct hw hg.measurable s n).comp (measurable_const.prodMk measurable_id)
  filter_upwards [ae_lt_top he (h.trans_ne (ENNReal.mul_ne_top (timeMass_finite _ _ _ _) hf))]
    with p hp
  rw [heatKernel,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hp.ne]

theorem heat_integrable (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) (hf : g q ≠ ∞) :
    Integrable (heatKernel w s g n q) (simplex (intensity d α) n q.1) :=
  ⟨(measurable_heatKernel_at hw hg.measurable s n q).aestronglyMeasurable,
    (heat_first hw hg hm n q hf).trans_lt
      (ENNReal.mul_ne_top (timeMass_finite _ _ _ _) hf).lt_top⟩

theorem term_bound (hN : SatisfiesMecke N P (intensity d α))
    (hw : Measurable w) (hg : IsHarmonic heat volume s g)
    (hm : ∫⁻ z, w z ∂levyMeasure α = ENNReal.ofReal c) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) (hf : g q ≠ ∞) :
    (∫⁻ ω, ‖term α w s g n q (N ω)‖ₑ ∂P) ≤ timeMass s (2*c) n q.1 * g q := by
  have h := I_first hN n q.1 (measurable_heatKernel_at hw hg.measurable s n q)
  rwa [heat_first hw hg hm n q hf,← mul_assoc,timeMass_mul c] at h

end NonlinearEW.Ordered
