import NonlinearEW.StrongSpaceInfinite
import NonlinearEW.StrongSpaceTrace

/-!
# Real L² coordinates and the heat kernel pairing
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat evolve
variable {t r : ℝ} {φ : Cutoff Space2}

abbrev SpatialL2 := Lp ℂ 2 (volume : Measure Space2)

def embed : 𝓢(Space2,ℂ) →ₗ[ℝ] SpatialL2 :=
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume).toLinearMap

lemma dense_embed : DenseRange embed :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)

def energy (φ : Cutoff Space2) (t : ℝ) (q : SpaceTime 2) : SpatialL2 :=
  (profile_L2 φ t q).toLp (profile φ t q)

lemma energy_square (φ : Cutoff Space2) (t : ℝ) (q : SpaceTime 2) :
    ‖energy φ t q‖ₑ ^ 2 = ∫⁻ x, ‖profile φ t q x‖ₑ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp (energy φ t q)).aestronglyMeasurable).mp (Lp.memLp _)
  rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),norm_sq_L2,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [(profile_L2 φ t q).coeFn_toLp] with x hx
  change energy φ t q x = _ at hx
  rw [hx,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

lemma energy_infinite (ht : 0 < t) (hφ : ∃ x, φ.val x ≠ 0) :
    (∫⁻ q, ‖energy φ t q‖ₑ ^ 2) = ∞ := by
  simp_rw [energy_square]
  exact infinite_trace ht hφ

def localizedBy (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) : CompactTest Space2 where
  val := φ.times ψ
  compact := by
    have he : ⇑(φ.times ψ) = φ.val • (⇑ψ) := funext fun x => Cutoff.times_apply _ _ _
    rw [he]
    exact φ.compact.smul_right

lemma energy_inner (ht : 0 < t) (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) (q : SpaceTime 2) :
    ⟪embed ψ,energy φ t q⟫ = ((localizedBy φ ψ).probe ht).phi q := by
  have he : (realTest (-1) ψ) (heatObs zero_lt_one φ t q) =
      ((localizedBy φ ψ).probe ht).phi q := eval_heat zero_lt_one ht φ ψ q
  rw [← he]
  change _ = RCLike.re (test (-1) ψ (heatObs zero_lt_one φ t q))
  rw [test_heatObs,←integral_re (integrable_pairing (profile_int φ t q) ψ),L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp 2 volume,(profile_L2 φ t q).coeFn_toLp] with x hx hy
  change embed ψ x = _ at hx
  change energy φ t q x = _ at hy
  rw [hx,hy,Complex.inner]
  simp [profile,slice,smul_eq_mul,mul_comm]
  split <;> simp

lemma energy_inner_meas (ht : 0 < t) (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) :
    Measurable (fun q => ⟪embed ψ,energy φ t q⟫) := by
  simp_rw [energy_inner ht]
  have hm := ((localizedBy φ ψ).probe ht).data.o.asTest.meas
  rw [Flat.Probe.kernel] at hm
  exact hm


def localAction (φ : Cutoff Space2) (v : Local Space2 r) (n : ℕ) :
    𝓢(Space2,ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((v.val n).toDistr.restrictScalars ℝ).comp
    ((SchwartzMap.smulLeftCLM ℂ (fun x => Complex.ofReal (φ.val x))).restrictScalars ℝ))

lemma localAction_eq {v : Local Space2 r} {n : ℕ} {ψ : 𝓢(Space2,ℂ)}
    (hn : (localizedBy φ ψ).level ≤ n) :
    (localizedBy φ ψ).realPair r v = localAction φ v n ψ :=
  (localizedBy φ ψ).realPair_eq hn v

/-- The action on multiplied tests is linear even though the choice of
the window used for each individual test can vary with its support. -/
def localPair (φ : Cutoff Space2) (v : Local Space2 r) : 𝓢(Space2,ℂ) →ₗ[ℝ] ℝ where
  toFun ψ := (localizedBy φ ψ).realPair r v
  map_add' ψ η := by
    let j := max (localizedBy φ ψ).level (localizedBy φ η).level
    let n := max (localizedBy φ (ψ+η)).level j
    rw [localAction_eq (n:=n) (le_max_left _ _),
      localAction_eq (n:=n) (le_trans (le_max_left _ _) (le_max_right _ _)),
      localAction_eq (n:=n) (le_trans (le_max_right _ _) (le_max_right _ _)),map_add]
  map_smul' c ψ := by
    let n := max (localizedBy φ (c • ψ)).level (localizedBy φ ψ).level
    rw [localAction_eq (n:=n) (le_max_left _ _),localAction_eq (n:=n) (le_max_right _ _),
      map_smul]
    rfl

lemma continuous_localPair (φ : Cutoff Space2) (r : ℝ) (ψ : 𝓢(Space2,ℂ)) :
    Continuous (fun v : Local Space2 r => localPair φ v ψ) :=
  (localizedBy φ ψ).continuous_realPair r

end NonlinearEW.StrongSpace
