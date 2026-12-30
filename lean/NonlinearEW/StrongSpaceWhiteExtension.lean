import NonlinearEW.StrongSpaceDriven
import NonlinearEW.HilbertGaussian

/-!
# Extension of white-noise agreement from Schwartz evaluations to the full Sobolev dual
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.Hilbert NonlinearEW.Sobolev
open scoped RealInnerProductSpace BesselPotentialSpace SchwartzMap

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : LevyIntegration.Noise d P} {W : ξ.Isonormal}

lemma white_norm_sq (W : ξ.Isonormal) {B : Test d} (hB : Transport.future B) :
    ‖W.W (Transport.l2 B)‖^2 = ∫ q, B.val q ^ 2 := by
  have hv := congrArg NNReal.toReal (Transport.test_variance hB)
  rw [Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)] at hv
  have hh := W.eval_sq (Transport.test_l2 B)
  rw [W.eval_eq (Transport.test_l2 B)] at hh
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,← sq]
  exact hh.trans hv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {F : Input d H}

lemma white_difference (F : Input d H) (W : ξ.Isonormal) (A B : H →L[ℝ] ℝ) :
    W.W (Transport.l2 (F.project A)) - W.W (Transport.l2 (F.project B)) =
      W.W (Transport.l2 (F.project (A-B))) := by
  rw [←map_sub]
  congr 1

lemma white_tendsto (hF : F.Future) (W : ξ.Isonormal)
    {A : H →L[ℝ] ℝ} {f : ℕ → H →L[ℝ] ℝ} (h : Tendsto f atTop (𝓝 A)) :
    Tendsto (fun i => W.W (Transport.l2 (F.project (f i)))) atTop
      (𝓝 (W.W (Transport.l2 (F.project A)))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (((tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2).mul_const
    (∫ q, ‖F.val q‖^2)).sqrt
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun i => ?_)
  rw [white_difference,←Real.sqrt_sq (norm_nonneg _),white_norm_sq W (hF.project _),
    ←integral_const_mul]
  apply Real.sqrt_le_sqrt
  refine integral_mono (F.project (f i-A)).sq (F.sq.const_mul _) (fun q => ?_)
  rw [Input.project_val,←sq_abs,←mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((f i-A).le_opNorm _) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {s : ℝ}

theorem white_of_tests {K : Input d H^{s}(E)} {Y : Ω → H^{s}(E)}
    (hK : K.Future) (hm : Measurable Y)
    (hY : ∀ ψ, (fun ω => realTest s ψ (Y ω)) =ᵐ[P]
      Transport.white W (K.project (realTest s ψ))) :
    IsWhiteIntegral K W Y := by
  refine ⟨hm,fun A => ?_⟩
  obtain ⟨ψ,hψ⟩ := dense_tests A
  obtain ⟨u,hu,hw⟩ := (tendstoInMeasure_of_tendsto_Lp (white_tendsto hK W hψ)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr (fun i => hY (ψ i)),hw] with ω hω hw
  have he : Tendsto (fun i => realTest s (ψ (u i)) (Y ω)) atTop (𝓝 (A (Y ω))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (Y ω)).continuous.tendsto A).comp (hψ.comp hu.tendsto_atTop)
  exact tendsto_nhds_unique (he.congr fun i => hω (u i)) hw

end NonlinearEW.StrongSpace
