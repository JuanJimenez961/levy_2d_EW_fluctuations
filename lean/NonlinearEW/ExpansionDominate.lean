import NonlinearEW.ExpansionObserved

/-! An integrable bound on the squared terms along a subsequence. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {V : ℕ → Ω → ℝ} {B : ℝ≥0∞}
variable {X : Ω → ℝ}

lemma Approximation.in_measure (h : Approximation P V X) :
    TendstoInMeasure P V atTop X :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) h.conv

lemma Approximation.dominate (h : Approximation P V X) :
    ∃ (j : ℕ → ℕ) (A : Ω → ℝ), Tendsto j atTop atTop ∧ Integrable A P ∧
      ∀ n, ∀ᵐ ω ∂P, V (j n) ω ^ 2 ≤ A ω := by
  have ht : Tendsto (fun n => energy P (V n-X)) atTop (𝓝 0) := by
    have h' := ENNReal.Tendsto.pow (n:=2) h.conv
    rw [zero_pow (by decide : 2 ≠ 0)] at h'
    exact h'.congr fun i => (energy_eq (((h.terms i).sub h.mem).aestronglyMeasurable)).symm
  have he (n : ℕ) : ∃ m, n ≤ m ∧ energy P (V m-X) ≤ (2⁻¹:ℝ≥0∞)^n := by
    obtain ⟨m,hm,hs⟩ := ((eventually_ge_atTop n).and
      (ht.eventually_lt_const (pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp)) : (0:ℝ≥0∞) < 2⁻¹ ^ n))).exists
    exact ⟨m,hm,hs.le⟩
  choose j hj hb using he
  let f := fun n ω => ‖(V (j n)-X) ω‖ₑ^2
  let F := fun ω => ∑' n, f n ω
  have hm (n) : AEMeasurable (f n) P :=
    (((h.terms (j n)).sub h.mem).aestronglyMeasurable.eNorm).pow_const _
  have hF : AEMeasurable F P := AEMeasurable.tsum hm
  have hfin : (∫⁻ ω, F ω ∂P) ≠ ∞ := by
    unfold F
    rw [lintegral_tsum hm]
    exact ne_top_of_le_ne_top ENNReal.ofNat_ne_top
      ((tsum_le_tsum (f:=fun n => energy P (V (j n)-X)) (g:=fun n => (2⁻¹:ℝ≥0∞)^n) hb).trans_eq ENNReal.tsum_geometric_two)
  have hs := integrable_toReal_of_lintegral_ne_top hF hfin
  have hi := (memLp_two_iff_integrable_sq h.mem.aestronglyMeasurable).mp h.mem
  refine ⟨j, fun ω => 2*((F ω).toReal+X ω^2),tendsto_atTop_mono hj tendsto_id,
    (hs.add hi).const_mul _,fun n => ?_⟩
  filter_upwards [ae_lt_top' hF hfin] with ω hω
  have hw := ENNReal.toReal_mono hω.ne (le_tsum (fun n => f n ω) n)
  change (‖V (j n) ω-X ω‖ₑ^2).toReal ≤ (F ω).toReal at hw
  rw [ENNReal.toReal_pow,Real.eNorm_eq_ofReal_abs,ENNReal.toReal_ofReal (abs_nonneg _),
    sq_abs] at hw
  nlinarith [sq_nonneg (V (j n) ω - 2 * X ω)]

end NonlinearEW.Sharp.Expansion
