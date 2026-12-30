import NonlinearEW.OrderedMomentAverage

/-!
# Delaying the start of a positive expansion

For any harmonic entrance law the expansion starting at a later
time has a deterministic initial measure. Moving that time down to
the actual start is monotone if the original compensator is retained.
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
attribute [local irreducible] chain link
variable {m : Env X} {a b : ℝ} {u : ℕ → ℝ}

omit [MeasurableSpace X] in
lemma link_time (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞)
    (ha : a ≤ b) (q : ℝ × X) (z : Atom X) :
    link ρ w b q z ≤ link ρ w a q z := by
  unfold link
  split
  next h => rw [ite_eq_left ⟨ha.trans_lt h.1,h.2⟩]
  exact zero_le

lemma chain_time (ha : a ≤ b) (n : ℕ) (q : ℝ × X) :
    chain ρ w b g m n q ≤ chain ρ w a g m n q := by
  induction n generalizing q with
  | zero => simp only [chain,le_refl]
  | succ n ih =>
    simp only [chain]
    exact lintegral_mono fun z => mul_le_mul' (link_time _ _ ha _ _) (ih _)

lemma chain_time_sup [SFinite m]
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g)
    (ha : ∀ k, s ≤ u k) (hu : Antitone u) (ht : Tendsto u atTop (𝓝 s))
    (n : ℕ) (q : ℝ × X) :
    chain ρ w s g m n q = ⨆ k, chain ρ w (u k) g m n q := by
  induction n generalizing q with
  | zero => simp [chain]
  | succ n ih =>
    let F := fun k (z : Atom X) =>
      link ρ w (u k) q z * chain ρ w (u k) g m n (z.1,z.2.1)
    have hm (k) : Measurable (F k) :=
      ((measurable_link ρ w _ hρ hw).comp
        ((measurable_const (a:=q)).prodMk measurable_id)).mul
        ((measurable_chain ρ w (u k) g hρ hw hg m n).comp
          (measurable_fst.prodMk measurable_snd.fst))
    have hmono : Monotone F :=
      fun _ _ h z => mul_le_mul' (link_time _ _ (hu h) _ _) (chain_time (hu h) _ _)
    apply le_antisymm
    · simp only [chain]
      rw [← lintegral_iSup hm hmono]
      refine lintegral_mono fun z => ?_
      by_cases hz : s < z.1 ∧ z.1 < q.1
      · obtain ⟨k,hk⟩ := (ht.eventually_lt_const hz.1).exists
        rw [ih,ENNReal.mul_iSup]
        refine iSup_le fun i => le_trans ?_ (le_iSup _ (max k i))
        unfold F link
        rw [ite_eq_left hz,ite_eq_left ⟨(hu (le_max_left k i)).trans_lt hk,hz.2⟩]
        exact mul_le_mul' le_rfl (chain_time (hu (le_max_right k i)) _ _)
      · rw [link,ite_eq_right hz,zero_mul]
        exact zero_le
    · exact iSup_le fun k => chain_time (ha k) _ _

def delayed (ρ : ℝ → X → X → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (s a : ℝ)
    (g : ℝ × X → ℝ≥0∞) (c : ℝ) (m : Env X) (q : ℝ × X) :=
  ENNReal.ofReal (Real.exp (-(c * (q.1-s)))) * ∑' n, chain ρ w a g m n q

lemma delayed_le (hc : 0 ≤ c) (ha : s ≤ a) (q : ℝ × X) :
    delayed ρ w s a g c m q ≤ sol ρ w a g c m q := by
  unfold delayed sol
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left ha _) hc)))) le_rfl

lemma delayed_sup [SFinite m]
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g)
    (ha : ∀ k, s ≤ u k) (hu : Antitone u) (ht : Tendsto u atTop (𝓝 s))
    (q : ℝ × X) :
    sol ρ w s g c m q = ⨆ k, delayed ρ w s (u k) g c m q := by
  let F := fun k n => chain ρ w (u k) g m n q
  have hmono : Monotone F := fun _ _ h n => chain_time (hu h) n q
  have hm : ∀ k, Measurable (F k) := fun k => measurable_of_countable _
  have he : (∑' n, chain ρ w s g m n q) = ⨆ k, ∑' n, chain ρ w (u k) g m n q := by
    simp_rw [chain_time_sup (m:=m) hρ hw hg ha hu ht _ q,← MeasureTheory.lintegral_count]
    exact lintegral_iSup hm hmono
  rw [sol,he,ENNReal.mul_iSup]
  rfl

lemma delayed_measurable
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (q : ℝ × X) :
    Measurable fun ω => delayed ρ w s a g c (N ω) q :=
  measurable_const.mul <| Measurable.tsum fun n =>
    (measurable_chain_kernel ρ w a g hρ hw hg N n).comp
      ((measurable_const (a:=q)).prodMk measurable_id)

end NonlinearEW.Ordered
