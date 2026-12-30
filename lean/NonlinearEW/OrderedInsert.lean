import NonlinearEW.OrderedExpansion

/-!
# Exact insertion of a single visit

A new atom contributes precisely the product of the solutions on its
two adjacent intervals, multiplied by its mark weight. The lower bound
uses minimality of the nonnegative chain sum. This complements the
upper bound from the pinned transition-density library.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type*} [MeasurableSpace X]
  {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞} {s : ℝ}

lemma chain_minimal
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m : Measure (Atom X)) [SFinite m]
    {U : ℝ × X → ℝ≥0∞}
    (hU : ∀ q, g q + (∫⁻ z, link ρ w s q z * U (z.1,z.2.1) ∂m) ≤ U q)
    (q : ℝ × X) : (∑' n, chain ρ w s g m n q) ≤ U q := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_chain_succ ρ w s g hρ hw hg m n q]
    exact le_trans (add_le_add le_rfl (lintegral_mono fun z => mul_le_mul' le_rfl
      (ih (z.1,z.2.1)))) (hU q)

lemma chain_injected
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m : Measure (Atom X)) [SFinite m]
    (p : Atom X) (hp : s < p.1) (A : ℝ≥0∞) (n : ℕ) (q : ℝ × X) :
    chain ρ w s (fun x => g x + link ρ w s x p * A) m n q =
      chain ρ w s g m n q +
        if p.1 < q.1 then w p.2.2 * A * chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q else 0 := by
  let K := kprof ρ p.1 p.2.1
  induction n generalizing q with
  | zero =>
    by_cases h : p.1 < q.1
    · simp only [chain,link,ite_eq_left (And.intro hp h),ite_eq_left h,kprof]
      ring
    · simp [chain,link,h]
  | succ n ih =>
    have h₁ : Measurable (fun z : Atom X =>
        link ρ w s q z * chain ρ w s g m n (z.1,z.2.1)) :=
      ((measurable_link ρ w s hρ hw).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_chain ρ w s g hρ hw hg m n).comp (measurable_fst.prodMk measurable_snd.fst))
    have h₂ : Measurable (fun z : Atom X =>
        link ρ w p.1 q z * chain ρ w p.1 K m n (z.1,z.2.1)) :=
      ((measurable_link ρ w p.1 hρ hw).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_chain ρ w p.1 K hρ hw (measurable_kprof ρ hρ _ _) m n).comp
          (measurable_fst.prodMk measurable_snd.fst))
    have hlink (z : Atom X) :
        link ρ w s q z * (if p.1 < z.1 then
          w p.2.2 * A * chain ρ w p.1 K m n (z.1,z.2.1) else 0) =
        w p.2.2 * A * (link ρ w p.1 q z * chain ρ w p.1 K m n (z.1,z.2.1)) := by
      by_cases hz : p.1 < z.1
      · simp only [link,hp.trans hz,hz,true_and,ite_true]
        ring
      · simp [link,hz]
    rw [chain,chain]
    simp_rw [ih,mul_add]
    rw [lintegral_add_left h₁]
    congr 1
    by_cases h : p.1 < q.1
    · rw [ite_eq_left h,chain,← lintegral_const_mul _ h₂]
      exact lintegral_congr hlink
    · rw [ite_eq_right h]
      have hn (z : Atom X) : ¬(p.1 < z.1 ∧ z.1 < q.1) := fun hz => h (hz.1.trans hz.2)
      change (∫⁻ z, link ρ w s q z * (if p.1 < z.1 then
        w p.2.2 * A * chain ρ w p.1 K m n (z.1,z.2.1) else 0) ∂m) = 0
      simp_rw [hlink]
      simp [link,hn]

variable [MeasurableSingletonClass X]

lemma tsum_chain_insert
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (m : Measure (Atom X)) [SFinite m]
    (p : Atom X) (hp : s < p.1) (q : ℝ × X) (hpq : p.1 < q.1) :
    (∑' n, chain ρ w s g (m + Measure.dirac p) n q) =
      (∑' n, chain ρ w s g m n q) + w p.2.2 * (∑' n, chain ρ w s g m n (p.1,p.2.1)) *
        ∑' n, chain ρ w p.1 (kprof ρ p.1 p.2.1) m n q := by
  have h := tsum_chain_add_dirac_le ρ w s g hρ hw hg m p hp q
  rw [ite_eq_left hpq] at h
  refine le_antisymm h ?_
  let A := ∑' n, chain ρ w s g m n (p.1,p.2.1)
  let U := fun x => ∑' n, chain ρ w s g (m + Measure.dirac p) n x
  let G := fun x => g x + link ρ w s x p * A
  have he : U (p.1,p.2.1) = A :=
    tsum_congr fun n => chain_add_dirac ρ w s g m p n _ le_rfl
  have hu (x : ℝ × X) :
      G x + (∫⁻ z, link ρ w s x z * U (z.1,z.2.1) ∂m) ≤ U x := by
    have hx := tsum_chain_eq ρ w s g hρ hw hg (m + Measure.dirac p) x
    rw [lintegral_add_measure,lintegral_dirac] at hx
    change U x = g x + ((∫⁻ z, link ρ w s x z * U (z.1,z.2.1) ∂m) +
      link ρ w s x p * U (p.1,p.2.1)) at hx
    rw [he] at hx
    rw [hx]
    exact le_of_eq (by unfold G; ac_rfl)
  have hG : Measurable G :=
    hg.add (((measurable_link ρ w s hρ hw).comp (measurable_id.prodMk measurable_const)).mul
      measurable_const)
  have hl := chain_minimal hρ hw hG m hu q
  unfold G at hl
  simp_rw [chain_injected hρ hw hg m p hp A,ite_eq_left hpq] at hl
  rw [tsum_add,ENNReal.tsum_mul_left] at hl
  exact hl

/-- Exact single-atom insertion for a general transition kernel and profile. -/
theorem sol_insert
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (c : ℝ)
    (m : Measure (Atom X)) [SFinite m] (p : Atom X) (hp : s < p.1)
    (q : ℝ × X) (hpq : p.1 < q.1) :
    sol ρ w s g c (m + Measure.dirac p) q = sol ρ w s g c m q +
      w p.2.2 * sol ρ w s g c m (p.1,p.2.1) *
        sol ρ w p.1 (kprof ρ p.1 p.2.1) c m q := by
  have he : ENNReal.ofReal (Real.exp (-(c * (q.1 - s)))) =
      ENNReal.ofReal (Real.exp (-(c * (p.1 - s)))) *
      ENNReal.ofReal (Real.exp (-(c * (q.1 - p.1)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  unfold sol
  rw [tsum_chain_insert hρ hw hg m p hp q hpq,mul_add,he]
  ring

end NonlinearEW.Ordered
