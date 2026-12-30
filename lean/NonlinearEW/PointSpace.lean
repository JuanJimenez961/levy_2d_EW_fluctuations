import NonlinearEW.PointLayer

/-! Spatial integral of the marked curvature bound at a fixed time. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}

attribute [local irreducible] current before
variable {k : ℕ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
  (hH : 0 < H) (hR : 0 < R) (hs : s ∈ Ioo 0 t)
  (hb : invLevel k ≤ Stein.cutoff α / (fluctScale α β * H))

include hα h₂ hβ hH hR hs hb in
omit [IsSFiniteKernel N] in
lemma spatial {ω : Ω} (hf : finitize (intensity 2 α) (N ω) = N ω)
    (hg : |before α (jump α β (invLevel k) t x) s (N ω)| ≤ R)
    (hi : Integrable (gain N α β (invLevel k) t x s ω) (volume.prod (levyMeasure α)))
    {U : Space 2 → ℝ} (he : ∀ y, U y = density (t-s) x y * Profile.flat.step N α β (s,y) k ω)
    (hu : Integrable U) (hc : Integrable (fun y => min (U y) H)) :
    ((∫ y, U y) - (∫ y, min (U y) H)) * boost α β (invLevel k) H ≤
      2 * Root.cost R * ∫ v, gain N α β (invLevel k) t x s ω v ∂volume.prod (levyMeasure α) := by
  rw [← integral_sub hu hc,← integral_mul_const,integral_prod _ hi,← integral_const_mul]
  refine integral_mono_ae ((hu.sub hc).mul_const _)
    (hi.integral_prod_left.const_mul _) ?_
  filter_upwards [hi.prod_right_ae] with y hy
  have hz := layer_int hα h₂ (invLevel_pos k) (mul_pos (fluctScale_pos hα h₂ hβ) hH)
  simp only [he,boost]
  rw [← mul_assoc]
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_mono (hz.const_mul _) (hy.const_mul _) (atom_bound hα h₂ hβ hH hR hs hb hf hg y)

include hN hα h₂ hβ hH hR hs hb in
lemma score_per_path (x : Space 2) :
    let X := stepUnit hN hα hβ k hs.1.le
    let V := fun ω => before α (jump α β (invLevel k) t x) s (N ω)
    ∀ᵐ ω ∂P,
      Integrable (gain N α β (invLevel k) t x s ω) (volume.prod (levyMeasure α)) →
      (deficit (V ω) - 3/R * |V ω| - 2 * ∫ y, clip X (t-s) x H (y,ω)) *
        boost α β (invLevel k) H ≤
        4 * Root.cost R * ∫ v, gain N α β (invLevel k) t x s ω v ∂volume.prod (levyMeasure α) := by
  let X := stepUnit hN hα hβ k hs.1.le
  let V := fun ω => before α (jump α β (invLevel k) t x) s (N ω)
  have hA := boost_nn hH hb
  have hc := (clip_int X (sub_pos.mpr hs.2) hH x).prod_left_ae
  filter_upwards [ae_finitize_eq hN,mass_eq hN hα hβ hs x k,hc] with ω hf hω hw
  intro hi
  by_cases hg : |V ω| ≤ R
  · let U : Space 2 → ℝ := fun y => X.prod (density (t-s) x) (y,ω)
    have hv : 0 ≤ 1 + V ω := hω.2 ▸ integral_nonneg (f:=U)
      (fun y => mul_nonneg (density_nn _ _ _) (X.nn _))
    have ht := spatial hα h₂ hβ hH hR hs hb hf hg hi (U:=U) (fun _ => rfl) hω.1 hw
    change ((∫ y, U y) - (∫ y, clip X (t-s) x H (y,ω))) * _ ≤ _ at ht
    have hm : (∫ y, U y) = 1 + V ω := hω.2
    rw [hm] at ht
    refine le_trans (b:=2 * ((1 + V ω - (∫ y, clip X (t-s) x H (y,ω))) *
      boost α β (invLevel k) H)) ?_ (by linarith only [ht])
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith [deficit_le_linear hv,mul_nonneg (by positivity : 0 ≤ 3/R) (abs_nonneg (V ω))]) hA
  have hn : 0 ≤ (∫ y, clip X (t-s) x H (y,ω)) := integral_nonneg (fun y => clip_nn X hH _)
  have hd : 3 ≤ 3/R * |V ω| :=
    le_trans (div_mul_cancel₀ (3:ℝ) hR.ne').symm.le
      (mul_le_mul_of_nonneg_left (le_of_not_ge hg) (by positivity))
  refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ hA)
    (mul_nonneg (mul_nonneg (by norm_num) (Root.cost_pos hR.le).le) ?_)
  · linarith [deficit_le (V ω)]
  · exact integral_nonneg fun v =>
      Root.weight_nn (α:=α) (t:=t) (N:=N) (j:=jump α β (invLevel k) t x)
        (ω,s,v)

end Point
end NonlinearEW.Compensator
