import NonlinearEW.StrongSpaceKernel

/-!
# Local square-integrable representatives force bounded L² test evaluations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat evolve
variable {t r : ℝ} {φ : Cutoff Space2}

/-- A global L² density for the distribution multiplied by a smooth cutoff. -/
def HasDensity (φ : Cutoff Space2) (v : Local Space2 r) :=
  ∃ f : Space2 → ℂ, MemLp f 2 volume ∧ ∀ ψ : 𝓢(Space2,ℂ),
    (localizedBy φ ψ).pairing r v = ∫ x, ψ x * f x

/-- Local square integrability in the usual sense of a distribution
represented on all compactly supported smooth tests by a function which
is square integrable on every compact set. -/
def LocalL2 (v : Local Space2 r) :=
  ∃ f : Space2 → ℂ, (∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) ∧
    ∀ ψ : CompactTest Space2, ψ.pairing r v = ∫ x, ψ.val x * f x

lemma LocalL2.density {v : Local Space2 r} (hv : LocalL2 v) (φ : Cutoff Space2) :
    HasDensity φ v := by
  obtain ⟨f,hf,hv⟩ := hv
  let K := tsupport φ.val
  have hK : IsCompact K := φ.compact
  have hf' := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr (hf K hK)
  obtain ⟨C,hC⟩ := φ.smooth.continuous.bounded_above_of_compact_support φ.compact
  have hφ : MemLp φ.val ∞ volume :=
    memLp_top_of_bound φ.smooth.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  refine ⟨φ.val • K.indicator f,hφ.smul hf',fun ψ => ?_⟩
  rw [hv]
  apply integral_congr_ae
  filter_upwards with x
  simp only [localizedBy,Cutoff.times_apply]
  change _ = ψ x * (φ.val x • K.indicator f x)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,smul_mul_assoc,mul_smul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul,zero_mul,mul_zero]

lemma pairing_L2 {f : Space2 → ℂ} (hf : MemLp f 2 volume) (ψ : 𝓢(Space2,ℂ)) :
    ‖∫ x, ψ x * f x‖ ≤ ‖hf.toLp f‖ * ‖embed ψ‖ := by
  have he : (∫ x, ψ x * f x) = inner ℂ (star (embed ψ)) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ψ.coeFn_toLp 2 volume,hf.coeFn_toLp,Lp.coeFn_star (embed ψ)]
      with x hx hy hs
    change embed ψ x = _ at hx
    simp only [RCLike.inner_apply,hy,hs,Pi.star_apply,hx,starRingEnd_apply,star_star,mul_comm]
  have hn : ‖star (embed ψ)‖ = ‖embed ψ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_L2,norm_sq_L2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star (embed ψ)] with x hx
    rw [hx,Pi.star_apply,norm_star]
  rw [he,mul_comm,←hn]
  exact norm_inner_le_norm _ _

lemma HasDensity.bounded {v : Local Space2 r} (hv : HasDensity φ v) :
    ∃ M : ℕ, ∀ ψ, |localPair φ v ψ| ≤ (M:ℝ) * ‖embed ψ‖ := by
  obtain ⟨f,hf,hv⟩ := hv
  obtain ⟨M,hM⟩ := exists_nat_ge ‖hf.toLp f‖
  refine ⟨M, fun ψ => ?_⟩
  change |((localizedBy φ ψ).pairing r v).re| ≤ _
  rw [hv]
  exact (Complex.abs_re_le_norm _).trans
    ((pairing_L2 hf ψ).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))

end NonlinearEW.StrongSpace
