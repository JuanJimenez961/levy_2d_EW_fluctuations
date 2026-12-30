import NonlinearEW.SharpSecondSections

/-!
# Contraction of the second kernel against the linear amplitude
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

def contraction (M : ℝ) := D.bound^2 * M * D.t

def phiMass := ∫ r, |D.phi r|

lemma contraction_nn (hM : 0 ≤ M) : 0 ≤ contraction D M := by
  unfold contraction
  positivity [D.ht]

lemma phiMass_nn : 0 ≤ phiMass D := integral_nonneg fun _ => abs_nonneg _

lemma q_mark (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hp : 0 < p) (hp' : α < p+1) :
    Integrable (fun z => |q D α a b z| * mark α a b z.2.2 ^ p) (intensity 2 α) ∧
      (∫ z, |q D α a b z| * mark α a b z.2.2 ^ p ∂intensity 2 α) ≤
        phiMass D * ((2-α)/(p+1-α) * M^(p+1-α)) := by
  have h := mark_power hα h₂ ha hM hlim hp'
  have he : (fun z => |q D α a b z| * mark α a b z.2.2 ^ p) =
      Stein.product (fun r => |D.phi r|) (fun z => |mark α a b z| ^ (p+1)) := by
    funext z
    have hn := mark_nn hα h₂ ha b z.2.2
    rw [q,Stein.product,Stein.product,abs_mul,abs_of_nonneg hn,
      Real.rpow_add_of_nonneg hn hp.le zero_le_one,Real.rpow_one]
    ring
  rw [he]
  have hi := Stein.separated (phi_int D).abs h.integ
  exact ⟨hi.1,hi.2.trans_le (mul_le_mul_of_nonneg_left h.bound (phiMass_nn D))⟩

lemma small_ceiling (hα : 1 < α) (hM : 1 ≤ M) : M^(2-α) ≤ M :=
  (Real.rpow_le_rpow_of_exponent_le hM (show 2-α ≤ 1 by linarith)).trans_eq (Real.rpow_one M)

lemma q_mark_one_scaled (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hsmall : M^(2-α) ≤ T) :
    Integrable (fun z => |q D α a b z| * mark α a b z.2.2) (intensity 2 α) ∧
      (∫ z, |q D α a b z| * mark α a b z.2.2 ∂intensity 2 α) ≤ phiMass D * T := by
  have h := q_mark D hα h₂ ha (zero_le_one.trans hM) hlim zero_lt_one (by linarith)
  simp only [Real.rpow_one,show (1:ℝ)+1=2 by norm_num,div_self (sub_pos.mpr h₂).ne',one_mul] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    hsmall (phiMass_nn D))⟩

lemma q_mark_one (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) :
    Integrable (fun z => |q D α a b z| * mark α a b z.2.2) (intensity 2 α) ∧
      (∫ z, |q D α a b z| * mark α a b z.2.2 ∂intensity 2 α) ≤ phiMass D * M :=
  q_mark_one_scaled D hα h₂ ha hM hlim (small_ceiling hα hM)

lemma q_mark_mid (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (hlim : b ≤ Stein.cutoff α) :
    Integrable (fun z => |q D α a b z| * mark α a b z.2.2 ^ mid α) (intensity 2 α) ∧
      (∫ z, |q D α a b z| * mark α a b z.2.2 ^ mid α ∂intensity 2 α) ≤ phiMass D * (2-α) := by
  have hp := mid_left h₂
  have h := q_mark D hα h₂ ha zero_le_one (by simpa using hlim)
    (zero_lt_one.trans (hα.trans hp)) (by linarith)
  rw [Real.one_rpow,mul_one] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (div_le_self (sub_pos.mpr h₂).le (by linarith)) (phiMass_nn D))⟩

lemma mark_budget_scaled (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hsmall : M^(2-α) ≤ T) :
    (∫⁻ z, weight β a b z * weight (noiseScale α) a b z ∂levyMeasure α) ≤
      ENNReal.ofReal (fluctScale α β * T) := by
  simp_rw [weight_scale hα h₂ hβ,mul_assoc,← sq,← ENNReal.rpow_two]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (fluctScale_pos hα h₂ hβ).le]
  refine mul_le_mul' le_rfl ((weight_bound hα h₂ ha (zero_le_one.trans hM) hlim h₂).trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [div_self (sub_pos.mpr h₂).ne',one_mul]
  exact hsmall

lemma mark_budget (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) :
    (∫⁻ z, weight β a b z * weight (noiseScale α) a b z ∂levyMeasure α) ≤
      ENNReal.ofReal (fluctScale α β * M) :=
  mark_budget_scaled hα h₂ hβ ha hM hlim (small_ceiling hα hM)

variable {D} {g : Z → ℝ} {z : Z}

lemma Side.contract_scaled (h : Side D α β a b z g) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 ≤ a) (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hsmall : M^(2-α) ≤ T)
    (hm : Measurable g) :
    Integrable (fun y => |g y| * |q D α a b y|) (intensity 2 α) ∧
    (∫ y, |g y| * |q D α a b y| ∂intensity 2 α) ≤
      contraction D T * fluctScale α β * mark α a b z.2.2 := by
  rcases h with ⟨τ,r,hτ,he,hr,hs⟩
  let w := fun u => weight β a b u * weight (noiseScale α) a b u
  have hw : Measurable w := (measurable_weight _ _ _).mul (measurable_weight _ _ _)
  let c := ENNReal.ofReal (D.bound * mark α a b z.2.2) * ENNReal.ofReal D.bound
  have hpoint (y : Z) : ‖g y‖ₑ * ‖q D α a b y‖ₑ ≤ c * link heat w 0 r (τ y) := by
    refine (mul_le_mul' (hs y) (q_enorm D hα h₂ ha b y)).trans_eq ?_
    simp only [link,w,he,c]
    split_ifs <;> ring
  have hd := bound_nn D
  have hs₀ := fluctScale_pos hα h₂ hβ
  have hw₀ := mark_nn hα h₂ ha b z.2.2
  have hm₀ := (Real.rpow_nonneg (zero_le_one.trans hM) (2-α)).trans hsmall
  have hbound : (∫⁻ y, ‖g y‖ₑ * ‖q D α a b y‖ₑ ∂intensity 2 α) ≤
      ENNReal.ofReal (contraction D T * fluctScale α β * mark α a b z.2.2) := by
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_const_mul' _ _ (by unfold c; finiteness),
      hτ.lintegral_comp (link_meas hw r),link_mass hw]
    refine (mul_le_mul' le_rfl (mul_le_mul' (mark_budget_scaled hα h₂ hβ ha hM hlim hsmall)
      (ENNReal.ofReal_le_ofReal hr.2))).trans_eq ?_
    unfold c contraction
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hi : Integrable (fun y => |g y| * |q D α a b y|) (intensity 2 α) := by
    refine ⟨(hm.norm.mul (q_meas D α a b).norm).aestronglyMeasurable,?_⟩
    change (∫⁻ y, ‖|g y| * |q D α a b y|‖ₑ ∂intensity 2 α) < ∞
    simpa only [eNorm_mul,Real.eNorm_eq_ofReal_abs,abs_abs] using hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have hh := ofReal_integral_norm_eq_lintegral_eNorm hi
  simp only [Real.norm_eq_abs,abs_mul,abs_abs,eNorm_mul,Real.eNorm_eq_ofReal_abs] at hh
  simp only [Real.eNorm_eq_ofReal_abs] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [contraction_nn D hm₀])).mp (hh.trans_le hbound)

lemma Side.contract (h : Side D α β a b z g) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 ≤ a) (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (hm : Measurable g) :
    Integrable (fun y => |g y| * |q D α a b y|) (intensity 2 α) ∧
    (∫ y, |g y| * |q D α a b y| ∂intensity 2 α) ≤
      contraction D M * fluctScale α β * mark α a b z.2.2 :=
  h.contract_scaled hα h₂ hβ ha hM hlim (small_ceiling hα hM) hm

end NonlinearEW.Sharp
