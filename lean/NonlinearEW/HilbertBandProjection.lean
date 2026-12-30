import NonlinearEW.HilbertLarge

/-!
# Recovery of the actual PAM band from Hilbert integrals

The deterministic heat projection identity is sufficient. The stochastic
identification below follows from Mecke integrability, the scalar mild
equation and stochastic Fubini. The two linear high-cut terms are kept as
a difference on the given noise.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
open NonlinearEW.White
namespace Input

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}
  {w : ℝ → ℝ≥0∞} {u : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}
  (F : Input 2 H)
  (L : H →L[ℝ] ℝ) {h : Space 2 → ℝ} {C : ℝ}
  (hL : ∀ q, L (F.val q) = if q.1 ∈ Ioo 0 T then evolve h (T-q.1) q.2 else 0)
include hL

lemma first_projection (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (ha₁ : a ≤ cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hC : ∀ x, ‖h x‖ ≤ C) :
    ∀ᵐ ω ∂P, Integrable (fun x => h x * Profile.flat.first α
      (weight β a (cutHeight β)) (N ω) (T,x)) ∧
      ∫ x, h x * Profile.flat.first α (weight β a (cutHeight β)) (N ω) (T,x) =
        L (fluctScale α β • (F.cut α N a ω - F.cut α N (cutHeight β) ω)) := by
  let G := fun r (_ : Env) => Profile.flat.real r
  have hG (r n) : G r n = 1 := ENNReal.toReal_one
  have hM : Measurable (uncurry G) := Profile.flat.real_meas.comp measurable_fst
  have hw := measurable_weight β a (cutHeight β)
  have hm := (lintegral_weight hα hβ.le ha ha₁).trans_ne ENNReal.ofReal_ne_top
  have hf := tested_fubini hN hw hm hh hi hC hM (B:=1) (T:=T) (by norm_num)
    (fun _ _ _ _ => rfl) (fun _ _ _ => by simp [hG])
  have hs : noiseScale α * fluctScale α β = β :=
    ((div_eq_iff (fluctScale_pos hα h₂ hβ).ne').mp (normalized_coupling hα h₂ hβ)).symm
  have hw' (z) : (weight β a (cutHeight β) z).toReal =
      β * (Ioc a (cutHeight β)).indicator id z := by
    by_cases hz : z ∈ Ioc a (cutHeight β)
    · rw [weight,indicator_of_mem hz,indicator_of_mem hz,ENNReal.toReal_ofReal
        (mul_nonneg hβ.le (ha.trans hz.1).le),id_eq]
    · simp [weight,indicator_of_notMem hz]
  have he (z n) : testedLink (weight β a (cutHeight β)) h T G z n =
      fluctScale α β * L (F.marked α (Ioc a (cutHeight β)) z) := by
    simp only [testedLink,hG,hw',marked,map_smul,smul_eq_mul,hL,mem_Ioo]
    split
    · linear_combination -((Ioc a (cutHeight β)).indicator id z.2.2 *
        evolve h (T-z.1) z.2.1) * hs
    · ring
  have hmi := F.marked_band_int hα ha (cutHeight β)
  filter_upwards [hf,F.cut_sub hN hα ha ha₁,
    sample_integrable hN (F.marked_meas α measurableSet_Ioc) hmi] with ω hω hcut hsam
  refine ⟨hω.1,hω.2.trans ?_⟩
  rw [Pi.sub_apply] at hcut
  simp only [hcut,compInt,he,integral_const_mul,centered,map_smul,map_sub,
    L.integral_comp_comm hsam,L.integral_comp_comm hmi,smul_eq_mul,mul_sub]

lemma remainder_projection (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha₁ : a ≤ cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hC : ∀ x, ‖h x‖ ≤ C) (ht : 0 < T) :
    ∀ᵐ ω ∂P, Integrable (fun x => h x * Profile.flat.remainder α β a (T,x) (N ω)) ∧
      ∫ x, h x * Profile.flat.remainder α β a (T,x) (N ω) =
        L (F.remainder N α β a T ω) := by
  have hI := F.residual_int hN hα hβ ha ha₁ T
  have hJ := (F.residualJump α β a T).projection_ae L (meckeOn_of_satisfiesMecke hN _) hI
  have he : ((F.residualJump α β a T).project L).val =
      testedLink (weight β a (cutHeight β)) h T (Profile.flat.residual α β a) := by
    funext z n
    simp only [residualJump,Jump.project,multiply,testedLink]
    split
    next hz =>
      rw [map_smul,hL,ite_eq_left (show (z.1,z.2.1).1 ∈ Ioo 0 T from hz),smul_eq_mul]
      ring
    · exact map_zero L
  filter_upwards [hJ,Profile.flat.tested_remainder_eq hN hα hβ ha ha₁ hh hi hC ht]
    with ω hω hω'
  rw [he] at hω
  exact ⟨hω'.1,hω'.2.trans hω.symm⟩

def bandApprox (N : Kernel Ω Profile.Z) (α β a T : ℝ) (ω : Ω) : H :=
  F.remainder N α β a T ω +
    fluctScale α β • (F.cut α N a ω - F.cut α N (cutHeight β) ω)

omit hL [CompleteSpace H] in
lemma bandApprox_meas (α β a T : ℝ) : Measurable (F.bandApprox N α β a T) :=
  (F.remainder_meas _ _ _ _).add
    (((F.cut_meas α a).sub (F.cut_meas α (cutHeight β))).const_smul _)

lemma band_projection (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (ha₁ : a ≤ cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hC : ∀ x, ‖h x‖ ≤ C) (ht : 0 < T) :
    ∀ᵐ ω ∂P, ∫ x, h x * ((Profile.flat.band α β a (N ω) (T,x)).toReal - 1) =
        L (F.bandApprox N α β a T ω) := by
  filter_upwards [F.first_projection L hL hN hα h₂ hβ ha ha₁ hh hi hC,
    F.remainder_projection L hL hN hα hβ.le ha ha₁ hh hi hC ht] with ω h₁ h₂'
  rw [bandApprox,map_add,← h₁.2,← h₂'.2,← integral_add h₂'.1 h₁.1]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [Profile.remainder,← mul_add,sub_add_cancel,
      show Profile.flat.real (T,x) = 1 from ENNReal.toReal_one])

end Input
end NonlinearEW.Hilbert
