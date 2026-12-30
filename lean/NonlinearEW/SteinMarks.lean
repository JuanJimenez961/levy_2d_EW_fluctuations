import NonlinearEW.SteinPoisson

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

variable {d : ℕ} {α l : ℝ}

def product (g : SpaceTime d → ℝ) (h : ℝ → ℝ) (z : Atom (Fin d → ℝ)) :=
  g (z.1,z.2.1) * h z.2.2

theorem separated {g : SpaceTime d → ℝ} {h : ℝ → ℝ} (hg : Integrable g)
    (hh : Integrable h (levyMeasure α)) : Integrable (product g h) (intensity d α) ∧
    (∫ z, product g h z ∂intensity d α) = (∫ q, g q)*(∫ z, h z ∂levyMeasure α) := by
  have he := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Fin d → ℝ))
    (levyMeasure α)
  exact ⟨(he.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp (hg.mul_prod hh),
    (he.integral_comp' (product g h)).symm.trans (integral_prod_mul _ _)⟩

def low (α l : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Ioc 0 l).indicator (fun z => (noiseScale α * z)^n)

def cutoff (α : ℝ) := (noiseScale α)⁻¹

def high (α : ℝ) : ℝ → ℝ :=
  (Ioi (cutoff α)).indicator (fun z => noiseScale α * z)

theorem low_moment (ha : 1<α) (h₂ : α<2) (hl : 0<l) {n : ℕ} (hn : α < n) :
    Integrable (low α l n) (levyMeasure α) ∧
    (∫ z, low α l n z ∂levyMeasure α) =
      noiseScale α^n * (α / (n-α) * l^((n:ℝ)-α)) := by
  have hp := zero_lt_one.trans ha
  have hs := noiseScale_pos ha h₂
  have hm : Measurable (fun z : ℝ => z^(n:ℝ)) := by fun_prop
  have he : (∫ z in Ioc 0 l, z^(n:ℝ) ∂levyMeasure α) = α / (n-α)*l^((n:ℝ)-α) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono (fun z hz => Real.rpow_nonneg hz.1.le _))
      hm.aestronglyMeasurable, lintegral_levy_small_power hp.le hn hl,
      ENNReal.toReal_ofReal (by have := sub_pos.mpr hn; positivity)]
  have hi : (∫ z, low α l n z ∂levyMeasure α) =
      noiseScale α^n * (α / (n-α) * l^((n:ℝ)-α)) := by
    rw [low,integral_indicator measurableSet_Ioc]
    simp_rw [mul_pow]
    rw [integral_const_mul,← he]
    simp only [Real.rpow_natCast]
  refine ⟨?_,hi⟩
  by_contra h
  have : 0 < noiseScale α^n * (α / (n-α) * l^((n:ℝ)-α)) := by
    have := sub_pos.mpr hn
    positivity
  exact this.ne' (hi.symm.trans (integral_undef h))

theorem inverse_power (ha : 1<α) (h₂ : α<2) (n : ℕ) :
    noiseScale α^n * (cutoff α)^((n:ℝ)-α) = (2-α)/α := by
  have hs := noiseScale_pos ha h₂
  rw [cutoff,Real.inv_rpow hs.le,Real.rpow_sub hs,Real.rpow_natCast,inv_div,
    ← noiseScale_pow ha h₂]
  field_simp

theorem full_low (ha : 1<α) (h₂ : α<2) {n : ℕ} (hn : α < n) :
    Integrable (low α (cutoff α) n) (levyMeasure α) ∧
    (∫ z, low α (cutoff α) n z ∂levyMeasure α) = (2-α)/(n-α) := by
  obtain ⟨hi,he⟩ := low_moment (l:=cutoff α) ha h₂ (inv_pos.mpr (noiseScale_pos ha h₂)) hn
  refine ⟨hi,he.trans ?_⟩
  rw [mul_left_comm,inverse_power ha h₂ n]
  have hp := zero_lt_one.trans ha
  have := sub_pos.mpr hn
  field_simp

theorem full_high (ha : 1<α) (h₂ : α<2) :
    Integrable (high α) (levyMeasure α) ∧
    (∫ z, high α z ∂levyMeasure α) = (2-α)/(α-1) := by
  have hl : 0 < cutoff α := inv_pos.mpr (noiseScale_pos ha h₂)
  have hp := zero_lt_one.trans ha
  have h₁ := sub_pos.mpr ha
  have he : (∫ z in Ioi (cutoff α), z ∂levyMeasure α) =
      α/(α-1)*(cutoff α)^(1-α) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f:=fun z : ℝ => z)
      ((ae_restrict_mem (μ:=levyMeasure α) (measurableSet_Ioi (a:=cutoff α))).mono (fun z hz => (hl.trans hz).le))
      measurable_id.aestronglyMeasurable, lintegral_levy_large_one ha hl,ENNReal.toReal_ofReal
        (by positivity)]
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr
    (((integrable_indicator_iff measurableSet_Ioi).mp
      (integrable_mark_above ha hl)).const_mul _),?_⟩
  have hh := inverse_power ha h₂ 1
  norm_num at hh
  rw [high,integral_indicator measurableSet_Ioi,integral_const_mul,he,mul_left_comm,hh]
  field_simp
end Stein
end NonlinearEW
