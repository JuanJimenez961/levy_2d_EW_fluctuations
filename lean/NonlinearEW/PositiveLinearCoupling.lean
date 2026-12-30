import NonlinearEW.PositiveCriticalScale

/-!
# The example with `β = b (2 - α)`

We also record the exact converse for a prescribed limit and the
normalization asymptotic along arbitrary approaches to the endpoint.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter Real Asymptotics
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open NonlinearEW.White (strength fluctScale)


section Limits
variable {ι : Type*} {l : Filter ι} {α β : ι → ℝ} {b k : ℝ}

theorem normalized_tendsto (ht : Tendsto α l (𝓝[<] 2)) (hb : ∀ᶠ i in l, 0 < β i)
    (h : Tendsto (fun i => effective (α i) (β i)) l (𝓝 k)) :
    Tendsto (fun i => fluctScale (α i) (β i) / √(2*(2-α i))) l (𝓝 (√(k/2))) := by
  obtain ⟨ha,ha'⟩ := tendsto_nhdsWithin_iff.mp ht
  have hu : Tendsto (fun i => 2*(2-α i)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (ha.const_sub 2).const_mul 2,?_⟩
    exact ha'.mono fun i hi => show 0 < 2*(2-α i) from mul_pos (by norm_num) (sub_pos.mpr hi)
  have hh := ((smallScale_tendsto.comp hu).neg.div_const 4).rexp
  have hx := ((h.div_const 2).mul hh).rpow (ha.inv₀ (by norm_num)) (Or.inr (by norm_num))
  rw [neg_zero,zero_div,exp_zero,mul_one,← one_div (2:ℝ),← Real.sqrt_eq_rpow] at hx
  refine hx.congr' ?_
  filter_upwards [ha.eventually_const_lt (by norm_num : (1:ℝ) < 2),ha',hb] with i hi ht' hb'
  exact (normalized_effective hi ht' hb').symm

theorem fluctScale_tendsto_zero (ht : Tendsto α l (𝓝[<] 2)) (hb : ∀ᶠ i in l, 0 < β i)
    (h : Tendsto (fun i => effective (α i) (β i)) l (𝓝 k)) :
    Tendsto (fun i => fluctScale (α i) (β i)) l (𝓝 0) := by
  obtain ⟨ha,ha'⟩ := tendsto_nhdsWithin_iff.mp ht
  have hx := (normalized_tendsto ht hb h).mul ((ha.const_sub 2).const_mul 2).sqrt
  simp only [sub_self,mul_zero,sqrt_zero] at hx
  refine hx.congr' ?_
  filter_upwards [ha'] with i hi
  exact div_mul_cancel₀ _ (sqrt_pos_of_pos (mul_pos (by norm_num) (sub_pos.mpr hi))).ne'

theorem fluctScale_equivalent (ht : Tendsto α l (𝓝[<] 2)) (hb : ∀ᶠ i in l, 0 < β i)
    (h : Tendsto (fun i => effective (α i) (β i)) l (𝓝 k)) (hk : 0 < k) :
    (fun i => fluctScale (α i) (β i)) ~[l] (fun i => √(k/2) * √(2*(2-α i))) := by
  have hx := (normalized_tendsto ht hb h).div_const (√(k/2))
  rw [div_self (by positivity)] at hx
  exact isEquivalent_of_tendsto_one (hx.congr fun i => by rw [Pi.div_apply,div_div,mul_comm])

theorem linear_coupling_limit (ht : Tendsto α l (𝓝[<] 2)) (hb : 0 < b) :
    Tendsto (fun i => effective (α i) (b*(2-α i))) l (𝓝 (2*b^2)) ∧
    (fun i => fluctScale (α i) (b*(2-α i))) ~[l] (fun i => b*√(2*(2-α i))) ∧
    Tendsto (fun i => fluctScale (α i) (b*(2-α i))) l (𝓝 0) := by
  have ha := (tendsto_nhdsWithin_iff.mp ht).2
  have hβ : ∀ᶠ i in l, 0 < b*(2-α i) := ha.mono fun _ h => mul_pos hb (sub_pos.mpr h)
  have hg := effective_tendsto ht (hβ.mono fun _ h => h.le)
    ((tendsto_const_nhds (x:=b)).congr' (ha.mono fun _ h =>
      (mul_div_cancel_right₀ b (sub_pos.mpr h).ne').symm))
  refine ⟨hg,?_,fluctScale_tendsto_zero ht hβ hg⟩
  have hs := fluctScale_equivalent ht hβ hg (by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq hb.le] at hs
  exact hs

end Limits

/-- Both limits in the example, taken from the left in the real parameter. -/
theorem linear_coupling {b : ℝ} (hb : 0 < b) :
    Tendsto (fun α : ℝ => g α (strength α (b*(2-α)))) (𝓝[<] 2) (𝓝 (2*b^2)) ∧
    (fun α : ℝ => fluctScale α (b*(2-α))) ~[𝓝[<] 2] (fun α => b*√(2*(2-α))) ∧
    Tendsto (fun α : ℝ => fluctScale α (b*(2-α))) (𝓝[<] 2) (𝓝 0) :=
  linear_coupling_limit tendsto_id hb

/-- Every nonnegative coupling limit can be reached with strictly positive
coefficients, including the endpoint zero. -/
theorem realize_coupling {k : ℝ} (hk : 0 ≤ k) :
    ∃ β : ℝ → ℝ, (∀ α < 2, 0 < β α) ∧
      Tendsto (fun α => effective α (β α)) (𝓝[<] 2) (𝓝 k) := by
  let β := fun α : ℝ => (√(k/2) + (2-α)) * (2-α)
  have hb (α : ℝ) (ha : α < 2) : 0 < β α :=
    mul_pos (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr ha)) (sub_pos.mpr ha)
  have ht : Tendsto (fun α : ℝ => α) (𝓝[<] 2) (𝓝 2) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨β,hb,(ratio_iff_effective tendsto_id
    (Eventually.mono self_mem_nhdsWithin fun α h => (hb α h).le) hk).mp ?_⟩
  have hu := (ht.const_sub 2).const_add (√(k/2))
  rw [sub_self,add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α ha
  exact (mul_div_cancel_right₀ _ (sub_pos.mpr ha).ne').symm

end NonlinearEW.Positive
