import NonlinearEW.OrderedPowerRange
import StablePAM.Moments.GeneralMoment

/-!
# Independence for the positive Picard iterates

These are the iterates of the moment inequality for restoring a
disjoint mark set to a fixed random background.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits)
attribute [local irreducible] sol finitize
variable {X : Type} [MeasurableSpace X]
  {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞}
  {s t c T r : ℝ} {n : ℕ} {p : Path X}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {μ : Measure (Atom X)} [SigmaFinite μ]
attribute [local irreducible] BK solK
variable {lam : Measure X} {A : ℝ≥0∞} {θ : ℝ} {q z : ℝ × X}

lemma BK_indicator {I : Set ℝ} (hI : MeasurableSet I) (m : Env X) (n : ℕ) (q : ℝ × X) :
    BK ρ (I.indicator w) s g lam c θ A m n q =
      BK ρ w s g lam c θ A (m.restrict (markSet I)) n q := by
  induction n generalizing q with
  | zero => simp only [BK]
  | succ n ih =>
    rw [BK_succ,BK_succ,sol_indicator _ _ _ _ hI]
    simp only [solK,sol_indicator _ _ _ _ hI,ih]

lemma BK_restrict_before (m : Env X) (n : ℕ) (q : ℝ × X) (ht : q.1 ≤ t) :
    BK ρ w s g lam c θ A (m.restrict (Prod.fst ⁻¹' Iio t)) n q =
      BK ρ w s g lam c θ A m n q := by
  induction n generalizing q with
  | zero => simp only [BK]
  | succ n ih =>
    rw [BK_succ,BK_succ,sol_restrict_before w c m q ht]
    refine congrArg (_ + A * ·) (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_)
    refine lintegral_congr fun v => ?_
    rw [ih (u,v) (hu.2.le.trans ht)]
    unfold solK
    exact congrArg (fun a : ℝ≥0∞ => a^(1+θ) * _) (sol_restrict_before (ρ:=ρ)
      (s:=u) (g:=kprof ρ u v) w c m q ht)

variable [SFinite lam]

lemma BK_measurable_at (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) :
    Measurable (fun ω => BK ρ w s g lam c θ A (N ω) n q) :=
  (measurable_BK_kernel ρ w s g (lam:=lam) hρ hw hg c θ A N n).comp
    ((measurable_const (a:=q)).prodMk measurable_id)

theorem BK_independent (hN : SatisfiesMecke N P μ)
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) :
    IndepFun (fun ω => solK ρ w c (N ω) z q)
      (fun ω => BK ρ w s g lam c θ A (N ω) n z) P := by
  let U : Set (Atom X) := Prod.fst ⁻¹' Ioo z.1 q.1
  let V : Set (Atom X) := Prod.fst ⁻¹' Iio z.1
  have hm : MeasurableSet U := measurable_fst measurableSet_Ioo
  have hn : MeasurableSet V := measurable_fst measurableSet_Iio
  have hd : Disjoint U V := Set.disjoint_left.mpr fun _ ha hb => lt_asymm ha.1 hb
  refine config_indep (F:=fun m => solK ρ w c m z q)
    (G:=fun m => BK ρ w s g lam c θ A m n z) hN hm hn hd
    (fun m => ?_) (fun m => BK_restrict_before m n z le_rfl) ?_ ?_
  · unfold solK
    exact sol_restrict_open_time _ _ _ _ m _ _
  · exact (measurable_solK_kernel _ _ hρ hw c (finitize (μ.restrict U))).comp
      ((measurable_const (a:=(z,q))).prodMk measurable_id)
  · exact BK_measurable_at (N:=finitize (μ.restrict V)) hρ hw hg

lemma BK_factor (hN : SatisfiesMecke N P μ)
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ ω, solK ρ w c (N ω) z q ^ r * BK ρ w s g lam c θ A (N ω) n z ∂P) =
      (∫⁻ ω, solK ρ w c (N ω) z q ^ r ∂P) *
      (∫⁻ ω, BK ρ w s g lam c θ A (N ω) n z ∂P) := by
  have hs : Measurable (fun ω => solK ρ w c (N ω) z q) :=
    (measurable_solK_kernel _ _ hρ hw c N).comp
      ((measurable_const (a:=(z,q))).prodMk measurable_id)
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hs.pow_const r)
    (BK_measurable_at hρ hw hg)
    ((BK_independent (z:=z) (q:=q) hN hρ hw hg).comp (measurable_id.pow_const r) measurable_id)

end NonlinearEW.Ordered
