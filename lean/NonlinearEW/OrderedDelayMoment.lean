import NonlinearEW.OrderedDelay

/-!
# Passing moment estimates to the original starting time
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
variable {q : ℝ × X} {B : ℝ≥0∞}

lemma later_times (ht : s < t) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo s t) ∧ Antitone u ∧ Tendsto u atTop (𝓝 s) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (tendsto_invLevel.eventually_lt_const (sub_pos.mpr ht))
  refine ⟨fun n => s + invLevel (n+k),fun n => ?_,?_,?_⟩
  · exact ⟨lt_add_of_pos_right _ (invLevel_pos _),
      by linarith [hk (n+k) (Nat.le_add_left k n)]⟩
  · exact fun i j hij => add_le_add_right
      ((antitone_nat_of_succ_le invLevel_anti) (Nat.add_le_add_right hij _)) _
  · simpa only [Function.comp_def,add_zero] using
      (tendsto_invLevel.comp (tendsto_add_atTop_nat k)).const_add s

omit [IsProbabilityMeasure P] in
theorem delay_moment (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hq : s < q.1)
    (hb : ∀ a ∈ Ioo s q.1, (∫⁻ ω, sol ρ w a g c (N ω) q ^ r ∂P) ≤ B) :
    (∫⁻ ω, sol ρ w s g c (N ω) q ^ r ∂P) ≤ B := by
  obtain ⟨u,ha,hu,ht⟩ := later_times hq
  let F := fun k ω => delayed ρ w s (u k) g c (N ω) q ^ r
  have hm (k) : Measurable (F k) := (delayed_measurable hρ hw hg q).pow_const r
  have hmono : Monotone F := fun _ _ h ω => ENNReal.rpow_le_rpow
    (mul_le_mul' le_rfl (tsum_le_tsum fun n => chain_time (hu h) n q)) hr
  have he (ω : Ω) : sol ρ w s g c (N ω) q ^ r = ⨆ k, F k ω := by
    rw [delayed_sup hρ hw hg (fun k => (ha k).1.le) hu ht,
      ENNReal.iSup_rpow_of_nonneg hr]
  rw [lintegral_congr he,lintegral_iSup hm hmono]
  refine iSup_le fun k => le_trans (lintegral_mono fun ω => ?_) (hb _ (ha k))
  exact ENNReal.rpow_le_rpow (delayed_le hc (ha k).1.le q) hr

end NonlinearEW.Ordered
