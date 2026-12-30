import NonlinearEW.CellChain

/-! Monotone convergence of the polynomial approximations to the positive chain series. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells


variable {w : ℝ → ℝ≥0∞}

lemma apply_le {K L : Base → Base → ℝ≥0∞} (hk : K ≤ L)
    {f g : Field} {m : Config} (hf : f m ≤ g m) (q : Base) :
    applyKernel w K f m q ≤ applyKernel w L g m q :=
  lintegral_mono (fun z => mul_le_mul' (mul_le_mul' (hk q (loc z)) le_rfl) (hf _))

lemma iterate_mono (w : ℝ → ℝ≥0∞) : Monotone (iterate w) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => intro m q; simp [iterate]
  | succ k ih =>
    intro m q
    simp only [iterate]
    exact add_le_add le_rfl (apply_le (kernel_mono (Nat.le_succ _)) (ih m) q)

def supIt (w : ℝ → ℝ≥0∞) : Field := fun m q => ⨆ k, iterate w k m q

lemma apply_supIt (hw : Measurable w) (m : Config) (q : Base) :
    1 + applyKernel w stepHeat (supIt w) m q ≤ supIt w m q := by
  let F := fun (i : ℕ) (z : Point) => kernel i q (loc z) * w z.2.2 * iterate w i m (loc z)
  have hm : ∀ i, Measurable (F i) := fun i =>
    ((((kernel_step i).meas).comp (measurable_const.prodMk loc_meas)).mul
      (hw.comp measurable_snd.snd)).mul (((iterate_simple hw i).meas m).comp loc_meas)
  have hmo : Monotone F :=
    fun i j h z => mul_le_mul' (mul_le_mul' (kernel_mono h _ _) le_rfl) (iterate_mono _ h m _)
  have e : applyKernel w stepHeat (supIt w) m q ≤ ∫⁻ z, ⨆ i, F i z ∂m := by
    apply lintegral_mono
    intro z
    simp only [supIt, ← kernel_sup, ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine iSup_le fun i => iSup_le fun j => le_iSup_of_le (max i j) ?_
    exact mul_le_mul' (mul_le_mul' (kernel_mono (le_max_right i j) q (loc z)) (le_refl (w z.2.2)))
      (iterate_mono w (le_max_left i j) m (loc z))
  refine le_trans (add_le_add le_rfl e) ?_
  rw [lintegral_iSup hm hmo, ENNReal.add_iSup]
  exact iSup_le fun i => le_iSup (fun k => iterate w k m q) (i+1)

def partialChain (w : ℝ → ℝ≥0∞) (k : ℕ) : Field := fun m q =>
  ∑ n ∈ Finset.range k, chain heat w 0 (fun _ => 1) m n q

lemma partialChain_succ (hw : Measurable w) (k : ℕ) (m : Config) [SFinite m] (q : Base) :
    partialChain w (k+1) m q = 1 + applyKernel w stepHeat (partialChain w k) m q := by
  unfold partialChain applyKernel
  rw [Finset.sum_range_succ', add_comm]
  simp only [chain,stepHeat_link,Finset.mul_sum]
  congr 1
  symm
  apply lintegral_finsetSum
  intro b _
  exact ((measurable_link heat w 0 measurable_heat hw).comp
    (measurable_const.prodMk measurable_id)).mul
      ((measurable_chain heat w 0 (fun _ => 1) measurable_heat hw measurable_const m b).comp loc_meas)

theorem iterate_limit (hw : Measurable w) (m : Config) [SFinite m] (q : Base) :
    (⨆ k, iterate w k m q) = ∑' n, chain heat w 0 (fun _ => 1) m n q := by
  rw [ENNReal.tsum_eq_iSup_nat]
  change _ = ⨆ k, partialChain w k m q
  apply le_antisymm
  · refine iSup_le fun i => le_iSup_of_le (i+1) ?_
    induction i generalizing q with
    | zero => simp [iterate,partialChain,chain]
    | succ i ih =>
      rw [iterate, partialChain_succ hw]
      exact add_le_add le_rfl (apply_le (kernel_le i) ih _)
  · apply iSup_le
    intro i
    change partialChain _ _ m q ≤ supIt w m q
    induction i generalizing q with
    | zero => simp [partialChain]
    | succ i ih =>
      rw [partialChain_succ hw]
      exact (add_le_add le_rfl (apply_le le_rfl ih q)).trans (apply_supIt hw m q)

end NonlinearEW.Cells
