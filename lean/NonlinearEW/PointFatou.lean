import NonlinearEW.PointLimit

/-! Fatou’s lemma removes the mark cutoff and retains the full power of the remaining time. -/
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

include hN hα h₂ hβ hR in
lemma integrated (ht : 0 < t) (hd : 0 < δ) (x : Space 2) :
    coefficient P N α β t δ R x * (t^(2-α)/(2-α)) ≤ 8 * Root.cost R := by
  have hc := Root.cost_pos hR.le
  have hτ := sub_pos.mpr h₂
  let C := coefficient P N α β t δ R x
  by_cases hC : 0 ≤ C
  swap
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity))
      (by positivity)
  let G := fun (k : ℕ) s => 4 * Root.cost R * rate P N α β (invLevel k) t x s
  let F := fun k s => ENNReal.ofReal (G k s)
  have hf : ∀ k, Integrable (G k) := fun k =>
    (time_bound hN hα hβ ht x k).2.1.const_mul _
  have hg : ∀ k, ∫⁻ s in Ioc 0 t, F k s ≤ ENNReal.ofReal (8*Root.cost R) := by
    intro k
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have hnn : 0 ≤ᵐ[volume] G k :=
      ae_of_all _ (fun s => mul_nonneg (by positivity) (rate_nn _ _ _ _ _ _ _ _))
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hf k) hnn]
    apply ENNReal.ofReal_le_ofReal
    unfold G
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (time_bound hN hα hβ ht x k).2.2
      (by positivity : 0 ≤ 4 * Root.cost R)).trans_eq (by ring)
  rw [← planar_integral ht h₂,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8 * Root.cost R)]
  by_cases hi : Integrable (fun s => C * (t-s)^(1-α)) (volume.restrict (Ioc 0 t))
  swap
  · rw [integral_undef hi,ENNReal.ofReal_zero]; exact zero_le
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] (fun s => C * (t-s)^(1-α)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  have hm (k) : AEMeasurable (F k) (volume.restrict (Ioc 0 t)) :=
    (hf k).aemeasurable.ennreal_ofReal.restrict
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le' (u:=atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hg).frequently))
  have ha : ∀ᵐ s ∂volume, ∀ k, goodTime P N α β (invLevel k) t x s :=
    ae_all_iff.mpr (fun k => (time_bound hN hα hβ ht x k).1)
  have ht' : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae ha,
    ae_restrict_of_ae ht'] with s hs h hs'
  exact gain_lower hN hα h₂ hβ hR ⟨hs.1,lt_of_le_of_ne hs.2 hs'⟩ hd x h

include hN hα h₂ hβ hR in
theorem score_bound (ht : 0 < t) (hd : 0 < δ) (x : Space 2) :
    (Thinning.score P N α β (t,x) - 9/R - 2*δ) *
      ((height δ)^(α-1) * t^(2-α)) * NonlinearEW.g α (strength α β) ≤
        8 * Root.cost R := by
  have hp := strength_pos hα hβ
  unfold strength at hp
  have h := integrated hN hα h₂ hβ hR ht hd x
  rw [coefficient,fluctScale,scale_pow hα h₂ hp.le] at h
  refine le_trans (le_of_eq ?_) h
  unfold NonlinearEW.g strength
  have hτ := sub_pos.mpr h₂
  field_simp

end Point
end NonlinearEW.Compensator
