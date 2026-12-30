import NonlinearEW.HilbertTop

/-!
# Tested mild equation for the finite lower truncations

This identity requires neither an upper cutoff nor smallness of the
coupling. It will give the finite-truncation Sobolev representative.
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

lemma top_fubini (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (ht : 0 < T)
    {h : Space 2 → ℝ} {C : ℝ} (hh : Measurable h) (hi : Integrable h)
    (hC : ∀ x, ‖h x‖ ≤ C) :
    ∀ᵐ ω ∂P, ∫ x, h x * ((Profile.flat.top α β a (N ω) (T,x)).toReal - 1) =
      compInt (testedLink (weightTop β a) h T (pre α β a)) (intensity 2 α) (N ω) := by
  have hw := measurable_weightTop β a
  have hm := lintegral_weightTop hα hβ ha
  have hf := tested_fubini hN hw (hm.trans_ne ENNReal.ofReal_ne_top) hh hi hC
    (pre_meas α β a) (B:=1) (T:=T) (by norm_num) (pre_pred α β a)
    (fun r hr _ => pre_mean hN hα hβ ha r hr)
  have h₁ := Profile.field_meas T α N hw (pre_meas α β a)
  have h₂ : Measurable (fun v : Space 2 × Ω =>
      (Profile.flat.top α β a (N v.2) (T,v.1)).toReal - 1) := by
    have h' := (Profile.flat.top_meas (N:=N) (α:=α) (β:=β) (a:=a)).comp
      (show Measurable (fun v : Space 2 × Ω => ((T,v.1),v.2)) by fun_prop)
    exact h'.ennreal_toReal.sub measurable_const
  have he := (Measure.ae_ae_comm (μ:=volume) (ν:=P) (p:=fun x ω =>
    compInt (fieldLink (weightTop β a) 0 (T,x) (pre α β a)) (intensity 2 α) (N ω) =
      (Profile.flat.top α β a (N ω) (T,x)).toReal - 1)
    (measurableSet_eq_fun h₁ h₂)).mp (ae_of_all _ fun x => by
      have h' := ae_compInt_profile hN hw Profile.flat.heatFlow (massTop_nonneg hα hβ ha)
        hm (T,x) ht.le (Profile.flat.finite _ ht.le)
      rwa [show (Profile.flat.val (T,x)).toReal = 1 from ENNReal.toReal_one] at h')
  filter_upwards [hf,he] with ω hω he'
  exact (integral_congr_ae (he'.mono fun x hx => congrArg (h x * ·) hx.symm)).trans hω.2

lemma top_projection (L : H →L[ℝ] ℝ) {h : Space 2 → ℝ} {C : ℝ}
    (hL : ∀ q, L (F.val q) = if q.1 ∈ Ioo 0 T then evolve h (T-q.1) q.2 else 0)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (ht : 0 < T)
    (hh : Measurable h) (hi : Integrable h) (hC : ∀ x, ‖h x‖ ≤ C) :
    ∀ᵐ ω ∂P, ∫ x, h x * ((Profile.flat.top α β a (N ω) (T,x)).toReal - 1) =
      L (F.last N α β a T (measurable_weightTop β a) ω) := by
  have hw := measurable_weightTop β a
  have hi' := F.last_int hN hα hβ ha T hw
    ((lintegral_weightTop hα hβ ha).trans_ne ENNReal.ofReal_ne_top)
  have he : ((F.lastJump α β a T hw).project L).val =
      testedLink (weightTop β a) h T (pre α β a) := by
    funext z n
    simp only [lastJump,Jump.project,multiply,testedLink]
    split
    next hz =>
      rw [map_smul,hL,ite_eq_left (show (z.1,z.2.1).1 ∈ Ioo 0 T from hz),smul_eq_mul]
      ring
    · exact map_zero L
  filter_upwards [top_fubini hN hα hβ ha ht hh hi hC,
    (F.lastJump α β a T hw).projection_ae L (meckeOn_of_satisfiesMecke hN _) hi']
      with ω hω hω'
  rw [he] at hω'
  exact hω.trans hω'.symm

end Input
end NonlinearEW.Hilbert
