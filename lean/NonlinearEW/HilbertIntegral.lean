import NonlinearEW.HilbertCut

/-!
# Construction and uniqueness of normalized Hilbert-valued stable integrals

The limit is taken in first mean along the entire right-hand filter at zero.
All statements concern the actual lower mark cut-offs on the given Poisson space.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α l b : ℝ}

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [IsProbabilityMeasure P] in
lemma exists_l1_limit (X : ℝ → Ω → H) (hi : ∀ l, 0 < l → Integrable (X l) P)
    (hc : ∀ ε > 0, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ l, 0 < l → l ≤ b →
      (∫ ω, ‖X l ω - X b ω‖ ∂P) < ε) :
    ∃ Y : Ω → H, StronglyMeasurable Y ∧ Integrable Y P ∧
      Tendsto (fun l => ∫ ω, ‖X l ω - Y ω‖ ∂P) (𝓝[>] 0) (𝓝 0) := by
  let Z : ℝ → Lp H 1 P := fun l => if h : 0 < l then (hi l h).toL1 _ else 0
  have hZ {l : ℝ} (hl : 0 < l) : Z l = (hi l hl).toL1 _ := dite_eq_left hl
  have hC : Cauchy (Filter.map Z (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    let U := {b : ℝ | 0 < b ∧ ∀ l, 0 < l → l ≤ b → (∫ ω, ‖X l ω - X b ω‖ ∂P) < ε}
    have hU : U ∈ 𝓝[>] (0 : ℝ) := inter_mem self_mem_nhdsWithin (hc ε hε)
    have hdist {l b : ℝ} (hl : l ∈ U) (hb : b ∈ U) (hlb : l ≤ b) : dist (Z l) (Z b) < ε := by
      rw [dist_eq_norm, hZ hl.1, hZ hb.1, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
      exact hb.2 l hl.1 hlb
    refine ⟨Z '' U, image_mem_map hU, ?_⟩
    rintro _ ⟨l,hl,rfl⟩ _ ⟨b,hb,rfl⟩
    rcases le_total l b with h|h
    · exact hdist hl hb h
    · rw [dist_comm]
      exact hdist hb hl h
  obtain ⟨Y,hY⟩ := CompleteSpace.complete hC
  have hlim : Tendsto Z (𝓝[>] 0) (𝓝 Y) := hY
  refine ⟨Y, Lp.stronglyMeasurable _, memLp_one_iff_integrable.mp (Lp.memLp _), ?_⟩
  apply (tendsto_iff_dist_tendsto_zero.mp hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Z l) Y, (hi l hl).coeFn_toL1] with ω hw hw'
  rw [hw, Pi.sub_apply, hZ hl, hw']

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure P] in
lemma tendsto_eLpNorm_of_l1 {ι : Type*} {f : Filter ι} {Y : ι → Ω → H}
    (hi : ∀ᶠ i in f, Integrable (Y i) P)
    (h : Tendsto (fun i => ∫ ω, ‖Y i ω‖ ∂P) f (𝓝 0)) :
    Tendsto (fun i => eLpNorm (Y i) 1 P) f (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [hi] with i hx
  rw [eLpNorm_one_eq_lintegral_eNorm hx.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hx]

/-- A version of the normalized stable integral, characterized in first mean. -/
structure IsIntegral (F : Input d H) (α : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ)))
    (P : Measure Ω) (X : Ω → H) : Prop where
  meas : Measurable X
  int : Integrable X P
  approx : Tendsto (fun l => ∫ ω, ‖F.cut α N l ω - X ω‖ ∂P) (𝓝[>] 0) (𝓝 0)

theorem exists_integral (F : Input d H) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (h₂ : α < 2) : ∃ X : Ω → H, IsIntegral F α N P X := by
  have ht : Tendsto (fun b => Real.sqrt ((∫ q, ‖F.val q‖^2) *
      ∫ z, Stein.low α b 2 z ∂levyMeasure α)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).rpow_const
      (p := 2-α) (Or.inr (sub_nonneg.mpr h₂.le))
    rw [Real.zero_rpow (sub_pos.mpr h₂).ne'] at h
    have hh := (((h.const_mul (α/(2-α))).const_mul (noiseScale α^2)).const_mul
      (∫ q, ‖F.val q‖^2)).sqrt
    simp only [mul_zero, Real.sqrt_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [(Stein.low_moment (n := 2) ha h₂ hb (by simpa)).2]
    simp
  obtain ⟨X,hm,hi,hX⟩ := exists_l1_limit (F.cut α N) (fun _ hl => F.cut_int hN ha hl)
    (fun ε hε => (ht.eventually (gt_mem_nhds hε)).mono
      (fun b hb l hl hlb => (F.cut_sub_l1 hN ha h₂ hl hlb).trans_lt hb))
  exact ⟨X,hm.measurable,hi,hX⟩

namespace IsIntegral

variable {F : Input d H} {X Y : Ω → H}

omit [IsSFiniteKernel N] [CompleteSpace H] in
theorem eLpNorm_approx (hX : IsIntegral F α N P X)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) :
    Tendsto (fun l => eLpNorm (F.cut α N l - X) 1 P) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_of_l1 (Y := fun l => F.cut α N l - X)
    (Eventually.mono self_mem_nhdsWithin (fun _ hl => (F.cut_int hN ha hl).sub hX.int)) hX.approx

omit [IsSFiniteKernel N] [CompleteSpace H] in
theorem ae_unique (hX : IsIntegral F α N P X) (hY : IsIntegral F α N P Y)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) : X =ᵐ[P] Y :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    one_ne_zero ENNReal.one_ne_top (hX.eLpNorm_approx hN ha))
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top
      (hY.eLpNorm_approx hN ha))

/-- A dimension-free bound that is uniform as the stable index tends to two. -/
theorem l1_le (hX : IsIntegral F α N P X) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (h₂ : α < 2) :
    (∫ ω, ‖X ω‖ ∂P) ≤
      Real.sqrt (∫ q, ‖F.val q‖^2) + 2 * ((∫ q, ‖F.val q‖) * ((2-α)/(α-1))) := by
  let B := Real.sqrt (∫ q, ‖F.val q‖^2) + 2 * ((∫ q, ‖F.val q‖) * ((2-α)/(α-1)))
  have ht := hX.approx.add_const B
  rw [zero_add] at ht
  apply ge_of_tendsto ht
  have hp : 0 < Stein.cutoff α := inv_pos.mpr (noiseScale_pos ha h₂)
  filter_upwards [Ioc_mem_nhdsGT hp] with l hl
  have hi := F.cut_int hN ha hl.1
  refine le_trans ?_ (add_le_add (le_refl _) (F.cut_l1 hN ha h₂ hl.1 hl.2))
  erw [← integral_add (hi.sub hX.int).norm hi.norm]
  refine integral_mono hX.int.norm ((hi.sub hX.int).norm.add hi.norm) (fun ω => ?_)
  simp only [Pi.sub_apply, norm_sub_rev (F.cut α N l ω)]
  exact norm_le_norm_sub_add _ _

end IsIntegral
end NonlinearEW.Hilbert
