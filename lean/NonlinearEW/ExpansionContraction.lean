import NonlinearEW.ExpansionEstimate

/-! Contraction of one heat kernel against the normalized linear amplitude. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)

def cap (M : ℝ) := D.bound * (M*D.t)

lemma cap_nn (hM : 0 ≤ M) : 0 ≤ cap D M :=
  mul_nonneg (bound_nn D) (mul_nonneg hM D.ht.le)

include hα h₂ hβ ha hM hlim in
lemma kernel_weight {r : SpaceTime 2} (ht : r.1 ≤ D.t) :
    Integrable (fun z => (link heat (weight β a b) 0 r z).toReal * |q D α a b z|)
      (intensity 2 α) ∧
    (∫ z, (link heat (weight β a b) 0 r z).toReal * |q D α a b z| ∂intensity 2 α) ≤
      cap D M * fluctScale α β := by
  let w := fun u => weight β a b u * weight (noiseScale α) a b u
  have hw : Measurable w := (measurable_weight _ _ _).mul (measurable_weight _ _ _)
  let G := fun z => (link heat (weight β a b) 0 r z).toReal * |q D α a b z|
  have hg : Measurable G :=
    (link_meas (measurable_weight _ _ _) _).ennreal_toReal.mul (q_meas D α a b).norm
  have hp (z : Z) : ‖G z‖ₑ ≤ ENNReal.ofReal D.bound * link heat w 0 r z := by
    unfold G
    rw [eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      Real.eNorm_eq_ofReal_abs (|q D α a b z|),abs_abs,← Real.eNorm_eq_ofReal_abs]
    refine (mul_le_mul' ENNReal.ofReal_toReal_le (q_enorm D hα h₂ ha.le b z)).trans_eq ?_
    simp only [link,w]
    split_ifs <;> ring
  have hc := cap_nn D (zero_le_one.trans hM)
  have hf := fluctScale_pos hα h₂ hβ
  have hd := bound_nn D
  have hm := zero_le_one.trans hM
  have hbound : (∫⁻ z, ‖G z‖ₑ ∂intensity 2 α) ≤
      ENNReal.ofReal (cap D M * fluctScale α β) := by
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,link_mass hw]
    refine (mul_le_mul' le_rfl (mul_le_mul' (mark_budget hα h₂ hβ ha.le hM hlim)
      (ENNReal.ofReal_le_ofReal ht))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    unfold cap
    congr 1
    ring
  have hi : Integrable G (intensity 2 α) :=
    ⟨hg.aestronglyMeasurable,hbound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  exact (integral_mono hi hi.norm (fun z => le_abs_self (G z))).trans
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ofReal_integral_norm_eq_lintegral_eNorm hi).trans_le hbound))


include hN hα hβ ha hb in
lemma last_bound (r : SpaceTime 2) (z : Z) (G : Ω → ℝ) (hG : ∀ ω, |G ω| ≤ C) :
    |∫ ω, fieldLink (weight β a b) 0 r (pre α β a b) z (N ω) * G ω ∂P| ≤
      (link heat (weight β a b) 0 r z).toReal * C := by
  by_cases hz : 0 < z.1
  · simp only [fieldLink,mul_assoc,integral_const_mul,abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (pre_delta_bound (r:=(z.1,z.2.1)) hN hα hβ.le ha hb hz.le hG)
      ENNReal.toReal_nonneg
  · simp [fieldLink,link,hz]

include hN hα h₂ hβ ha hb hM hlim in
lemma past_link {r : SpaceTime 2} (hr : 0 ≤ r.1) (ht : r.1 ≤ D.t)
    {F : ℝ → ℝ} {B : ℝ} (hF : Measurable F) (hB : ∀ x, |F x| ≤ B) (hC : 0 ≤ C)
    (hf : ∀ x y, |F (x+y)-F x| ≤ C*|y|) :
    |∫ ω, (pre α β a b r (N ω)-1) * F (J D α a b (N ω)) ∂P| ≤
       C*(cap D M*fluctScale α β) := by
  have he := integral_congr_ae ((field_ae hN hα hβ.le ha hb hr).mono
    (fun ω h => congrArg (· * F (J D α a b (N ω))) h))
  rw [he,J,(field_first hN hα hβ.le ha hb r).dual hN (q_meas D _ _ _)
    (q_int D hα h₂ ha hb) hF hB]
  have hm := kernel_weight D hα h₂ hβ ha hM hlim ht
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hm.1.const_mul C) ?_).trans ?_)
  · filter_upwards with z
    apply le_trans (last_bound hN hα hβ ha hb r z _ (fun _ => hf _ _))
    exact (mul_left_comm _ _ _).le
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm.2 hC

end NonlinearEW.Sharp.Expansion
