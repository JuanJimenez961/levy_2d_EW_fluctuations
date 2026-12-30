import NonlinearEW.PrekopaBox
import NonlinearEW.SmallBall

/-!
# Distribution functions of convex observations under the exponential law

A single sequence of continuous integrands exhausts the positive orthant and
approximates the closed sublevel set, including points of equality.
-/
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Prekopa
variable {a b p q : ℝ}

variable {n : ℕ} {T : Vec n → ℝ}

def orthant (n : ℕ) : Set (Vec n) := univ.pi fun _ => Ioi 0
lemma mem_orthant {x : Vec n} : x ∈ orthant n ↔ ∀ i, 0 < x i := by simp [orthant]
lemma meas_orthant : MeasurableSet (orthant n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

def density (x : Vec n) := Real.exp (-(∑ i, x i))

lemma int_density (n : ℕ) : IntegrableOn (density : Vec n → ℝ) (orthant n) := by
  rw [IntegrableOn, volume_pi, orthant, Measure.restrict_pi_pi]
  have hi := Integrable.fin_nat_prod (n := n)
    (μ := fun _ => (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun _ x => Real.exp (-1*x))
    (fun _ => integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) _)
  simpa only [neg_one_mul, ← Real.exp_sum, Finset.sum_neg_distrib] using! hi

def level (T : Vec n → ℝ) (u : ℝ) :=
  ∫ x in orthant n, {x | T x ≤ u}.indicator density x

def penalty (k : ℕ) (T : Vec n → ℝ) (u : ℝ) (x : Vec n) :=
  Real.exp (-(∑ i, x i) - (k:ℝ) * max (T x-u) 0)

lemma penalty_cont (hc : ContinuousOn T (orthant n)) (k : ℕ) (u : ℝ) :
    ContinuousOn (penalty k T u) (orthant n) := by unfold penalty; fun_prop

lemma penalty_mix (ht : ConvexOn ℝ (orthant n) T)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : p+q = 1) (k : ℕ) (u w : ℝ)
    {x y : Vec n} (hx : x ∈ orthant n) (hy : y ∈ orthant n) :
    penalty k T u x ^ p * penalty k T w y ^ q ≤
      penalty k T (p*u+q*w) (p • x + q • y) := by
  have e := ht.2 hx hy hp hq hw
  simp only [smul_eq_mul] at e
  have h : max (T (p • x + q • y) - (p*u+q*w)) 0 ≤
      p * max (T x-u) 0 + q * max (T y-w) 0 := by
    refine max_le ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_max_left (T x-u) 0) hp,
      mul_le_mul_of_nonneg_left (le_max_left (T y-w) 0) hq]
  simp only [penalty, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

def domain (n k : ℕ) := box n ((k:ℝ)+2)⁻¹ ((k:ℝ)+2)

lemma domain_sub (n k : ℕ) : domain n k ⊆ orthant n :=
  fun _ hx => mem_orthant.mpr fun i => lt_of_lt_of_le (by positivity) (box_iff.mp hx i).1

lemma domain_eventually {x : Vec n} (hx : x ∈ orthant n) :
    ∀ᶠ k in atTop, x ∈ domain n k := by
  have hc : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop := by
    exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2))
      tendsto_natCast_atTop_atTop
  simp only [domain, box_iff]
  rw [eventually_all]
  intro i
  exact (hc.inv_tendsto_atTop.eventually (ge_mem_nhds (mem_orthant.mp hx i))).and
    (hc.eventually (eventually_ge_atTop _))

lemma penalty_limit (u : ℝ) (x : Vec n) (hx : x ∈ orthant n) :
    Tendsto (fun k => (domain n k).indicator (penalty k T u) x) atTop
      (𝓝 ({x | T x ≤ u}.indicator density x)) := by
  refine Tendsto.congr' (f₁ := fun k => penalty k T u x)
    ((domain_eventually hx).mono fun k hk => (indicator_of_mem hk _).symm) ?_
  by_cases e : T x ≤ u
  · rw [indicator_of_mem (show x ∈ {x | T x ≤ u} from e)]
    simpa only [penalty, max_eq_right (sub_nonpos.mpr e), mul_zero, sub_zero, density]
      using! (tendsto_const_nhds (x := density x) (f := (atTop : Filter ℕ)))
  rw [indicator_of_notMem (show x ∉ {x | T x ≤ u} from e)]
  have hp := sub_pos.mpr (lt_of_not_ge e)
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp
  unfold penalty
  simp only [max_eq_left hp.le]
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_atBot.2 fun c => (hh.eventually (eventually_ge_atTop (-(∑ i, x i)-c))).mono
    fun k he => by linarith

lemma level_limit (hc : ContinuousOn T (orthant n)) (u : ℝ) :
    Tendsto (fun k => ∫ x in domain n k, penalty k T u x) atTop (𝓝 (level T u)) := by
  have e : ∀ k : ℕ, (∫ x in domain n k, penalty k T u x) =
      ∫ x in orthant n, (domain n k).indicator (penalty k T u) x := by
    intro k
    rw [setIntegral_indicator (show MeasurableSet (domain n k) from measurable_box), inter_eq_self_of_subset_right (domain_sub n k)]
  simp_rw [e]
  apply tendsto_integral_of_dominated_convergence density _ (int_density n)
  · intro k
    apply ae_of_all
    intro x
    by_cases he : x ∈ domain n k
    · rw [indicator_of_mem he, Real.norm_eq_abs, penalty, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
    · rw [indicator_of_notMem he, norm_zero]
      exact (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem (μ := volume) meas_orthant] with x hx
    exact penalty_limit u x hx
  · intro k
    exact (aestronglyMeasurable_indicator_iff measurable_box).2
      (((penalty_cont hc k u).mono (domain_sub n k)).aestronglyMeasurable measurable_box)

theorem level_log_concave (hc : ContinuousOn T (orthant n)) (ht : ConvexOn ℝ (orthant n) T)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : p+q = 1) (u w : ℝ) :
    level T u ^ p * level T w ^ q ≤ level T (p*u+q*w) := by
  refine le_of_tendsto_of_tendsto
    (((level_limit hc u).rpow_const (.inr hp)).mul ((level_limit hc w).rpow_const (.inr hq)))
    (level_limit hc _) (Eventually.of_forall fun k => ?_)
  have hb : ((k:ℝ)+2)⁻¹ < ((k:ℝ)+2) := by
    have hc : 1 < ((k:ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (inv_lt_one_of_one_lt₀ hc).trans hc
  apply box_PL hb hp hq hw ((penalty_cont hc k u).mono (domain_sub n k))
    ((penalty_cont hc k w).mono (domain_sub n k))
    ((penalty_cont hc k _).mono (domain_sub n k))
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _)
  exact fun _ hx _ hy => penalty_mix ht hp hq hw k u w
    (domain_sub n k hx) (domain_sub n k hy)

end NonlinearEW.Prekopa
