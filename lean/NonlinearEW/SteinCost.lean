import NonlinearEW.SteinJump

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {μ : Measure (Atom (Fin d → ℝ))}
  [SigmaFinite μ] {q : Atom (Fin d → ℝ) → ℝ} {Y : Ω → ℝ} {C α l : ℝ}

variable {M : ℝ}

theorem covariance (B : Test d) (ha : 1<α) (h₂ : α<2) :
    Integrable (part B α (cutoff α) 2) (intensity d α) ∧
      (∫ z, part B α (cutoff α) 2 z ∂intensity d α) = (B.variance:ℝ) := by
  obtain ⟨hi,he⟩ := full_low (n:=2) ha h₂ (by norm_num; exact h₂)
  obtain ⟨hi',he'⟩ := separated B.sq hi
  refine ⟨hi',he'.trans ?_⟩
  rw [he, Nat.cast_ofNat,div_self (sub_pos.mpr h₂).ne',mul_one]
  rfl

def bound (B : Test d) (M α : ℝ) := factor B.variance *
  (M * ((B.variance:ℝ) * ((2-α)/(3-α))) + 2 * ((∫ t, |B.val t|)*((2-α)/(α-1))))

def surplus (B : Test d) (α l : ℝ) := factor B.variance *
  (B.variance * (noiseScale α^2 * (α/(2-α)*l^(2-α))))

theorem exact_cost (B : Test d) (M : ℝ) (ha : 1<α) (h₂ : α<2) (hl : 0<l) :
    Integrable (rest B α l M) (intensity d α) ∧
      (∫ z, rest B α l M z ∂intensity d α) = bound B M α + surplus B α l := by
  obtain ⟨i₂,e₂⟩ := low_moment (n:=2) ha h₂ hl (by norm_num; exact h₂)
  obtain ⟨i₃,e₃⟩ := full_low (n:=3) ha h₂ (by norm_num; linarith)
  obtain ⟨i₁,e₁⟩ := full_high ha h₂
  obtain ⟨ia,ea⟩ := separated B.sq i₂
  obtain ⟨ib,eb⟩ := separated B.sq i₃
  obtain ⟨ic,ec⟩ := separated B.int.abs i₁
  refine ⟨((ia.add (ib.const_mul M)).add (ic.const_mul 2)).const_mul _,?_⟩
  unfold rest part tail bound surplus
  erw [integral_const_mul,integral_add (ia.add (ib.const_mul M)) (ic.const_mul 2),
    integral_add ia (ib.const_mul M),integral_const_mul,integral_const_mul,ea,eb,ec,e₁,e₂,e₃]
  simp only [Nat.cast_ofNat, show (B.variance:ℝ) = ∫ q, (B.val q)^2 by rfl]
  ring

theorem cut_int (B : Test d) (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hl : 0<l) : Integrable (signedCut B α N l) P := by
  have hi (g : Test d) : Integrable (cut g α N l) P :=
    detMarkIntegral_integrable (g.amplitude_meas α) measurableSet_Ioi hN
      (integrable_markAmplitude (g.amplitude_int α) (integrable_mark_above ha hl))
  exact (hi B).sub (hi B.opposite)

theorem approximation (B : Test d) (hN : SatisfiesMecke N P (intensity d α)) (ha : 1<α)
    (hX : IsIntegral B α N P Y) (hf : LipschitzWith 1 f) :
    Tendsto (fun l => ∫ ω, f (signedCut B α N l ω) ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, f (Y ω) ∂P)) := by
  apply tendsto_integral_of_L1' (F:=fun l ω => f (signedCut B α N l ω))
  · filter_upwards [self_mem_nhdsWithin] with l hl
    exact lip_int hf (cut_int B hN ha hl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hX.approx
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards with l
  have hM := (hf.continuous.measurable.comp (measurable_signedCut (N:=N) B α l)).sub
    (hf.continuous.measurable.comp hX.meas)
  exact eLpNorm_mono hM.aestronglyMeasurable (fun ω => lip hf _ _)

theorem integral_bound (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1<α) (h₂ : α<2) (hM : ∀ t, |B.val t| ≤ M) (hv : 0<B.variance)
    (hX : IsIntegral B α N P Y) (hf : LipschitzWith 1 f) :
    |(∫ ω, f (Y ω) ∂P) - ∫ x, f x ∂gaussianReal 0 B.variance| ≤ bound B M α := by
  have ht : Tendsto (fun l => bound B M α + surplus B α l) (𝓝[>] 0) (𝓝 (bound B M α)) := by
    have he : Tendsto (fun l : ℝ => l^(2-α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr h₂).ne'] using
        (tendsto_nhdsWithin_of_tendsto_nhds (f:=fun l : ℝ => l^(2-α))
          (s:=Ioi 0) (a:=0) ((Real.continuousAt_rpow_const 0 (2-α) (Or.inr (sub_nonneg.mpr h₂.le))).tendsto))
    simpa [surplus] using (((((he.const_mul (α/(2-α))).const_mul (noiseScale α^2)).const_mul
      (B.variance:ℝ)).const_mul (factor B.variance)).const_add (bound B M α))
  apply le_of_tendsto_of_tendsto ((approximation B hN ha hX hf).sub_const _).abs ht
  have hlc : 0 < cutoff α := inv_pos.mpr (noiseScale_pos ha h₂)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlc)] with l hl hle
  obtain ⟨hi,he⟩ := covariance B ha h₂
  obtain ⟨hr,er⟩ := exact_cost B M ha h₂ hl
  obtain ⟨hmark,hrep⟩ := Joint.one_cut B hN ha hl
  rw [← er]
  exact noise_error hN hv (measurable_markAmplitude (B.meas.const_mul _) measurableSet_Ioi) hmark
    (measurable_signedCut B α l) (cut_int B hN ha hl) (hrep.mono fun ω h => h.2)
    hi hr he (jump B ha h₂ hl (le_of_lt hle) hM hv) hf
end Stein
end NonlinearEW
