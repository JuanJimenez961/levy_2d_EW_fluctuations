import NonlinearEW.SharpSecondDomain
import NonlinearEW.CutoffUniform

/-!
# Exact tested Duhamel formula on every positive finite band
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

/-- The positive predictable solution, including all earlier jumps of the band. -/
def pre (α β a b : ℝ) := profileVersion α (weight β a b) 0 flat.val (mass α β a b)

def lastJump (α a b : ℝ) (F : SpaceTime 2 → Env → ℝ) (z : Z) (n : Env) :=
  q D α a b z * F (z.1,z.2.1) n

lemma pre_meas (α β a b : ℝ) : Measurable (uncurry (pre α β a b)) :=
  measurable_profileVersion _ (measurable_weight _ _ _) _ _ flat.heatFlow.measurable

lemma pre_pred (α β a b : ℝ) (r : SpaceTime 2) (z : Z) (n : Env) (h : r.1 ≤ z.1) :
    pre α β a b r (n + Measure.dirac z) = pre α β a b r n :=
  profileVersion_add_dirac _ _ _ _ _ _ _ _ h

omit [IsSFiniteKernel N] in
lemma pre_ae (hN : SatisfiesMecke N P (intensity 2 α)) (β a b : ℝ) :
    ∀ᵐ ω ∂P, ∀ r, pre α β a b r (N ω) = flat.bandAt N α β a b r ω := by
  filter_upwards [ae_finitize_eq hN] with ω hω
  intro r
  simp only [pre,profileVersion,hω]
  rfl

lemma band_mean (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (r : SpaceTime 2) (hr : 0 ≤ r.1) :
    (∫⁻ ω, sol heat (weight β a b) 0 flat.val (mass α β a b) (N ω) r ∂P) = 1 :=
  lintegral_sol _ _ _ _ hN isTransitionDensity_heat (measurable_weight β a b) flat.heatFlow
    (mass_nonneg hα hβ ha hb) (lintegral_weight hα hβ ha hb) r hr

lemma pre_mean (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (r : SpaceTime 2) (hr : 0 ≤ r.1) :
    (∫⁻ ω, ‖pre α β a b r (N ω)‖ₑ ∂P) ≤ 1 := by
  refine (lintegral_mono_ae ?_).trans (band_mean hN hα hβ ha hb r hr).le
  filter_upwards [pre_ae hN β a b] with ω hω
  rw [hω,bandAt,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

lemma pre_int_mean (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (r : SpaceTime 2) (hr : 0 ≤ r.1) :
    Integrable (fun ω => pre α β a b r (N ω)) P ∧
      (∫ ω, pre α β a b r (N ω) ∂P) = 1 := by
  have hm' := (pre_meas α β a b).comp
    (show Measurable fun ω : Ω => (r,N ω) from measurable_const.prodMk N.measurable)
  have hm : Measurable fun ω => pre α β a b r (N ω) := hm'
  refine ⟨⟨hm.aestronglyMeasurable,(pre_mean hN hα hβ ha hb r hr).trans_lt ENNReal.one_lt_top⟩,?_⟩
  have he : (fun ω => pre α β a b r (N ω)) =ᵐ[P] flat.bandAt N α β a b r :=
    (pre_ae hN β a b).mono fun _ h => h r
  exact (integral_congr_ae he).trans ((flat.bandAt_mean hN hα hβ ha hb r hr).trans
    ENNReal.toReal_one)

variable {F : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}

lemma last_meas (α a b : ℝ) (hm : Measurable (uncurry F)) :
    Measurable (uncurry (lastJump D α a b F)) :=
  ((q_meas D α a b).comp measurable_fst).mul
    (hm.comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd))

lemma last_pred (α a b : ℝ)
    (hp : ∀ (r : SpaceTime 2) (z : Z) (n : Env), r.1 ≤ z.1 → F r (n+Measure.dirac z) = F r n) :
    IsPredictableFun (lastJump D α a b F) := by
  intro z y n h
  simp only [lastJump,hp (z.1,z.2.1) y n h]

lemma last_eq (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (b : ℝ) (F : SpaceTime 2 → Env → ℝ) :
    lastJump D α a b F = testedLink (weight (noiseScale α) a b) D.h D.t F := by
  funext z n
  have he : (weight (noiseScale α) a b z.2.2).toReal = mark α a b z.2.2 := by
    rw [← mark_enorm hα h₂ ha,Real.eNorm_eq_ofReal (mark_nn hα h₂ ha b z.2.2),
      ENNReal.toReal_ofReal (mark_nn hα h₂ ha b z.2.2)]
  simp only [lastJump,q,Stein.product,Flat.Probe.phi,testedLink,mem_Ioo,he]
  split_ifs <;> ring

omit [IsSFiniteKernel N] in
lemma last_first (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b)
    (hm : Measurable (uncurry F))
    (hp : ∀ (r : SpaceTime 2) (z : Z) (n : Env), r.1 ≤ z.1 → F r (n+Measure.dirac z) = F r n)
    (hB : B ≠ ∞)
    (hf : ∀ r : SpaceTime 2, 0 ≤ r.1 → r.1 ≤ D.t → (∫⁻ ω, ‖F r (N ω)‖ₑ ∂P) ≤ B) :
    First N P α (lastJump D α a b F) := by
  refine ⟨last_meas D _ _ _ hm,last_pred D _ _ _ hp,?_⟩
  have hh := tested_energy (α:=α) (N:=N) (T:=D.t) (measurable_weight (noiseScale α) a b)
    D.measurable D.integrable D.bounded hm (p:=1) le_rfl (by norm_num) hB
    (fun r hr ht => by simpa only [ENNReal.rpow_one] using hf r hr ht)
  simp only [ENNReal.rpow_one,lintegral_weight hα (noiseScale_pos hα h₂).le ha hb] at hh
  rw [last_eq D hα h₂ ha.le]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top D.integrable.hasFiniteIntegral.ne ENNReal.ofReal_ne_top)) hB)) hh

lemma pre_first (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) :
    First N P α (lastJump D α a b (pre α β a b)) :=
  last_first D hα h₂ ha hb (pre_meas _ _ _ _) (pre_pred _ _ _ _) ENNReal.one_ne_top
    (fun r hr _ => pre_mean hN hα hβ ha hb r hr)


theorem raw_duhamel (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) :
    ∀ᵐ ω ∂P, ∫ x, D.h x * (flat.bandAt N α β a b (D.t,x) ω - 1) =
      compInt (testedLink (weight β a b) D.h D.t (pre α β a b)) (intensity 2 α) (N ω) := by
  have hw := measurable_weight β a b
  have hm := lintegral_weight hα hβ ha hb
  have hf := tested_fubini hN hw (hm.trans_ne ENNReal.ofReal_ne_top)
    D.measurable D.integrable D.bounded (pre_meas α β a b) (B:=1) (T:=D.t)
    ENNReal.one_ne_top (pre_pred α β a b) (fun r hr _ => pre_mean hN hα hβ ha hb r hr)
  have h₁ := Profile.field_meas D.t α N hw (pre_meas α β a b)
  have h₂ : Measurable (fun v : Space 2 × Ω => flat.bandAt N α β a b (D.t,v.1) v.2 - 1) :=
    ((flat.bandAt_meas (N:=N) (α:=α) (β:=β) (b:=a) (L:=b)).comp
      (show Measurable (fun v : Space 2 × Ω => ((D.t,v.1),v.2)) by fun_prop)).sub_const 1
  have he := (Measure.ae_ae_comm (μ:=volume) (ν:=P) (p:=fun x ω =>
    compInt (fieldLink (weight β a b) 0 (D.t,x) (pre α β a b)) (intensity 2 α) (N ω) =
      flat.bandAt N α β a b (D.t,x) ω - 1) (measurableSet_eq_fun h₁ h₂)).mp
    (ae_of_all _ fun x => by
      have h' := ae_compInt_profile hN hw flat.heatFlow (mass_nonneg hα hβ ha hb)
        hm (D.t,x) D.ht.le (flat.finite _ D.ht.le)
      rw [show (flat.val (D.t,x)).toReal = 1 from ENNReal.toReal_one] at h'
      exact h')
  filter_upwards [hf,he] with ω hω he'
  exact (integral_congr_ae (he'.mono fun x hx => congrArg (D.h x * ·) hx.symm)).trans hω.2

theorem duhamel (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) :
    ∀ᵐ ω ∂P, Y D N α β a b ω =
      compInt (lastJump D α a b (pre α β a b)) (intensity 2 α) (N ω) := by
  have he (z : Z) (n : Env) : testedLink (weight β a b) D.h D.t (pre α β a b) z n =
      fluctScale α β * lastJump D α a b (pre α β a b) z n := by
    simp only [lastJump,q,Stein.product,Flat.Probe.phi,testedLink,mem_Ioo,
      mark_weight hα h₂ hβ ha.le]
    split_ifs <;> ring
  filter_upwards [raw_duhamel D hN hα hβ.le ha hb] with ω hω
  rw [Y,hω]
  simp only [compInt,he,integral_const_mul,← mul_sub]
  exact mul_div_cancel_left₀ _ (fluctScale_pos hα h₂ hβ).ne'

lemma Y_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (Y D N α β a b) P :=
  ((pre_first D hN hα h₂ hβ.le ha hb).integrable hN).congr ((duhamel D hN hα h₂ hβ ha hb).mono fun _ h => h.symm)

end NonlinearEW.Sharp
