import NonlinearEW.SharpSecondPoint
import NonlinearEW.SharpSecondInsert

/-!
# Exact extraction of the second term and the cubic remainder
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

def prior (α β a b : ℝ) (r : SpaceTime 2) (n : Env) :=
  flat.first α (weight β a b) (finitize (intensity 2 α) n) r

lemma inner_eq (α β a b : ℝ) :
    innerJump α (K D α β a b) = lastJump D α a b (prior α β a b) := by
  funext z n
  simp only [innerJump,single,K,compInt,lastJump,prior,first,firstLink,fieldLink,Profile.real,
    show ∀ r, flat.val r = 1 from fun _ => rfl,ENNReal.toReal_one,mul_one,integral_const_mul,
    mul_sub]

omit [IsSFiniteKernel N] in
lemma prior_ae (hN : SatisfiesMecke N P (intensity 2 α)) (β a b : ℝ) :
    ∀ᵐ ω ∂P, ∀ r, prior α β a b r (N ω) = flat.first α (weight β a b) (N ω) r := by
  filter_upwards [ae_finitize_eq hN] with ω hω
  intro r
  rw [prior,hω]

lemma prior_meas (α β a b : ℝ) : Measurable (uncurry (prior α β a b)) := by
  let κ : Kernel (SpaceTime 2 × Env) Z :=
    (finitize (intensity 2 α)).comap (@Prod.snd (SpaceTime 2) Env) measurable_snd
  have h : Measurable (uncurry (fun u : SpaceTime 2 × Env =>
      fun z : Z => (link heat (weight β a b) 0 u.1 z).toReal)) :=
    ((measurable_link heat _ 0 measurable_heat (measurable_weight β a b)).comp
      (measurable_fst.fst.prodMk measurable_snd)).ennreal_toReal
  have hm := (h.stronglyMeasurable.integral_kernel_prod_right (κ:=κ)).measurable.sub
    (h.stronglyMeasurable.integral_kernel_prod_right (κ:=Kernel.const _ (intensity 2 α))).measurable
  change Measurable (fun u : SpaceTime 2 × Env => prior α β a b u.1 u.2)
  simp only [prior,first,firstLink,fieldLink,compInt,Profile.real,
    show ∀ r, flat.val r = 1 from fun _ => rfl,ENNReal.toReal_one,mul_one]
  exact hm

omit [IsSFiniteKernel N] in
lemma prior_first (N : Kernel Ω Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (r : SpaceTime 2) (hr : 0 ≤ r.1) :
    First N P α (flat.firstLink (weight β a b) r) :=
  ⟨first_meas _ (measurable_weight _ _ _) r,first_pred _ _ _,
    first_int _ (measurable_weight _ _ _) (lintegral_weight hα hβ ha hb) r hr⟩

lemma prior_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2)
    (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    (∫⁻ ω, ‖prior α β a b r (N ω)‖ₑ^p ∂P) ≤ ENNReal.ofReal (cost α β p T) := by
  rw [lintegral_congr_ae ((prior_ae hN β a b).mono
    (fun _ h => congrArg (fun x : ℝ => ‖x‖ₑ^p) (h r))),← mul_one (ENNReal.ofReal _)]
  refine heat_step hN hα hβ ha hb hmax hp hp₂
    (F:=fun r _ => flat.real r) (flat.real_meas.comp measurable_fst) r hr ht
    (prior_first N P hα hβ ha hb r hr) ENNReal.one_ne_top ?_
  intro u _ _
  simp [Profile.real,flat]

lemma second_point (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (hc : cost α β p T ≤ 1/4)
    (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    (∫⁻ ω, ‖pre α β a b r (N ω) - 1 - prior α β a b r (N ω)‖ₑ^p ∂P) ≤
      ENNReal.ofReal (cost α β p T) * (ENNReal.ofReal (cost α β p T) * 4) := by
  let F := fun u n => pre α β a b u n - 1
  have hm : Measurable (uncurry F) := (pre_meas α β a b).sub_const 1
  have h₁ := field_first hN hα hβ ha hb r
  have h₂ := prior_first N P hα hβ ha hb r hr
  have he : fieldLink (weight β a b) 0 r F = fun z n =>
      fieldLink (weight β a b) 0 r (pre α β a b) z n -
        flat.firstLink (weight β a b) r z n := by
    funext z n
    simp only [F,fieldLink,firstLink,Profile.real,show ∀ u, flat.val u = 1 from fun _ => rfl,
      ENNReal.toReal_one,mul_sub]
  have hi : First N P α (fieldLink (weight β a b) 0 r F) := he.symm ▸ h₁.sub h₂
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (heat_step hN hα hβ ha hb hmax hp hp₂
    hm r hr ht hi (by finiteness) (centered hN hα hβ ha hb hmax hp hp₂ hc))
  filter_upwards [field_ae hN hα hβ ha hb hr,prior_ae hN β a b,h₁.sub_ae h₂ hN]
    with ω hf hp' hs
  rw [he,hf,hp' r,hs]
  rfl

lemma tail_eq (α β a b : ℝ) : tailJump D α β a b =
    lastJump D α a b (fun r n => pre α β a b r n - 1) := by
  funext z n
  simp [tailJump,lastJump,mul_sub]

lemma cubic_eq (α β a b : ℝ) :
    (fun z n => tailJump D α β a b z n - innerJump α (K D α β a b) z n) =
    lastJump D α a b (fun r n => pre α β a b r n - 1 - prior α β a b r n) := by
  funext z n
  simp [tail_eq,inner_eq,lastJump,mul_sub]


lemma link_mass {w : ℝ → ℝ≥0∞} (hw : Measurable w) (α : ℝ) (r : SpaceTime 2) :
    (∫⁻ y, link heat w 0 r y ∂intensity 2 α) =
      (∫⁻ z, w z ∂levyMeasure α) * ENNReal.ofReal r.1 := by
  have h := lintegral_link_mul heat w 0 flat.val (ν:=levyMeasure α) isTransitionDensity_heat
    hw flat.heatFlow r (G:=fun _ => 1) measurable_const
  simp only [show ∀ u, flat.val u = 1 from fun _ => rfl,mul_one,one_mul,setLIntegral_const,
    Real.volume_Ioo,sub_zero] at h
  exact h

lemma K_row_bound (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (z : Z) :
    (∫⁻ y, ‖K D α β a b z y‖ₑ ∂intensity 2 α) ≤
      ‖q D α a b z‖ₑ * (ENNReal.ofReal (mass α β a b) * ENNReal.ofReal D.t) := by
  by_cases hz : z.1 ∈ Ioo 0 D.t
  · simp only [K,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    refine mul_le_mul' le_rfl ((lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans ?_)
    rw [link_mass (measurable_weight _ _ _),lintegral_weight hα hβ ha hb]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hz.2.le)
  · have hq : q D α a b z = 0 := by simp [q,Stein.product,Flat.Probe.phi,hz]
    simp [K,hq]

lemma K_pair (hα : 1 < α) (h₂ : α < 2) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) :
    Pair α (K D α β a b) := by
  have hm := K_meas D α β a b
  refine ⟨hm,K_before D α β a b,hm.aestronglyMeasurable,?_⟩
  change (∫⁻ u, ‖uncurry (K D α β a b) u‖ₑ ∂(intensity 2 α).prod (intensity 2 α)) < ∞
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  refine (lintegral_mono (K_row_bound D hα hβ ha hb)).trans_lt ?_
  rw [lintegral_mul_const' _ _ (by finiteness)]
  exact ENNReal.mul_lt_top (q_int D hα h₂ ha hb).hasFiniteIntegral (by finiteness)

lemma R_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (fun ω => R D α β a b (N ω)) P :=
  ((K_pair D hα h₂ hβ ha hb).first hN).integrable hN

lemma cubic_ae (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) :
    ∀ᵐ ω ∂P, Y D N α β a b ω - J D α a b (N ω) - R D α β a b (N ω) =
      compInt (lastJump D α a b (fun r n => pre α β a b r n - 1 - prior α β a b r n))
        (intensity 2 α) (N ω) := by
  have h := (tail_first D hN hα h₂ hβ.le ha hb).sub_ae ((K_pair D hα h₂ hβ.le ha hb).first hN) hN
  filter_upwards [tail_ae D hN hα h₂ hβ ha hb,h] with ω hω hω'
  rw [hω,← cubic_eq,hω']
  rfl

end NonlinearEW.Sharp
