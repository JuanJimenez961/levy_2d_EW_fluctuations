import NonlinearEW.PositiveNormalRate
import NonlinearEW.OrderedPair
import NonlinearEW.SteinCost
import NonlinearEW.LinearTest

/-!
# The first homogeneous chaos on the same Poisson space

The deterministic kernel has the original mark as its weight. It has
a finite second moment even when the first moment on small marks is
infinite. Its compensated integral is defined by the ordered L² isometry.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
abbrev Z := Atom Plane
abbrev Path := Ordered.Path Plane
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}

def supported (T : ℝ) (B : Test 2) : Prop :=
  ∀ᵐ q ∂(volume : Measure (SpaceTime 2)), q.1 ∉ Ioo 0 T → B.val q = 0

def clipped (B : Test 2) (L : ℝ) (z : Z) :=
  B.val (z.1,z.2.1) * (Ioc 0 L).indicator id z.2.2

lemma clipped_meas (B : Test 2) (L : ℝ) : Measurable (clipped B L) :=
  (B.meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((measurable_id.indicator measurableSet_Ioc).comp measurable_snd.snd)

lemma support_ae (hB : supported T B) (α : ℝ) :
    ∀ᵐ z ∂intensity 2 α, z.1 ∉ Ioo 0 T → B.val (z.1,z.2.1) = 0 := by
  have hm := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure Plane) (levyMeasure α)
  have hs : ∀ᵐ z ∂(volume : Measure (SpaceTime 2)).prod (levyMeasure α),
      z.1.1 ∉ Ioo 0 T → B.val z.1 = 0 := Measure.quasiMeasurePreserving_fst.ae hB
  exact hm.symm.quasiMeasurePreserving.ae hs

lemma eval_preserving (α T : ℝ) :
    MeasurePreserving (fun p : Path => p 0)
      (Ordered.simplex (intensity 2 α) 1 T) ((intensity 2 α).restrict (Ordered.past T)) := by
  have hm := measurable_pi_apply (X:=fun _ : ℕ => Z) 0
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS,← setLIntegral_one,← setLIntegral_one,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS]
  have hf : Measurable (((fun p : Path => p 0) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator (hm hS)
  rw [Ordered.simplex_step 0 T hf]
  refine lintegral_congr fun z => ?_
  rw [Ordered.simplex_zero,lintegral_dirac]
  by_cases hz : z ∈ S <;> simp [hz]

lemma eval_ae {R : Z → Prop} (h : ∀ᵐ z ∂intensity 2 α, R z) (T : ℝ) :
    ∀ᵐ p ∂Ordered.simplex (intensity 2 α) 1 T, R (p 0) :=
  (eval_preserving α T).quasiMeasurePreserving.ae (ae_restrict_of_ae h)

lemma eval_integral {f : Z → ℝ} (hm : Measurable f)
    (hs : ∀ᵐ z ∂intensity 2 α, z.1 ∉ Ioo 0 T → f z = 0) :
    (∫ p, f (p 0) ∂Ordered.simplex (intensity 2 α) 1 T) = ∫ z, f z ∂intensity 2 α := by
  have he := eval_preserving α T
  refine (integral_map he.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans ?_
  rw [he.map_eq]
  exact setIntegral_eq_integral_of_ae_compl_eq_zero
    (hs.mono fun _ hz h => hz (fun h' => h h'.2))

lemma clipped_min (B : Test 2) (a b : ℝ) (z : Z) :
    clipped B a z * clipped B b z = (clipped B (min a b) z)^2 := by
  by_cases ha : z.2.2 ∈ Ioc 0 a
  · by_cases hb : z.2.2 ∈ Ioc 0 b
    · have h : z.2.2 ∈ Ioc 0 (min a b) := ⟨ha.1,le_min ha.2 hb.2⟩
      simp [clipped,ha,hb,h,sq]
    have h : z.2.2 ∉ Ioc 0 (min a b) := fun hz => hb ⟨hz.1,hz.2.trans (min_le_right _ _)⟩
    simp [clipped,hb,h]
  have h : z.2.2 ∉ Ioc 0 (min a b) := fun hz => ha ⟨hz.1,hz.2.trans (min_le_left _ _)⟩
  simp [clipped,ha,h]

def mass (α L : ℝ) := α / (2-α) * L ^ (2-α)

lemma clipped_sq (B : Test 2) (ha : 1 < α) (hb : α < 2) (hL : 0 < L) :
    Integrable (fun z => clipped B L z ^ 2) (intensity 2 α) ∧
    (∫ z, clipped B L z ^ 2 ∂intensity 2 α) = (B.variance:ℝ) * mass α L := by
  have h₀ := noiseScale_pos ha hb
  have hw := Stein.low_moment (n:=2) ha hb hL (by norm_num;exact hb)
  have hi := Stein.separated B.sq hw.1
  have he : (fun z => clipped B L z ^ 2) =
      fun z => (noiseScale α ^ 2)⁻¹ *
        Stein.product (fun q => B.val q ^ 2) (Stein.low α L 2) z := by
    funext z
    by_cases hz : z.2.2 ∈ Ioc 0 L
    · simp only [clipped,Stein.product,Stein.low,indicator_of_mem hz,id_eq]
      field_simp
    · simp [clipped,Stein.product,Stein.low,hz]
  rw [he]
  refine ⟨hi.1.const_mul _,?_⟩
  rw [integral_const_mul,hi.2,hw.2,Nat.cast_ofNat]
  change _ = (∫ q, B.val q ^ 2) * (α / (2-α) * L ^ (2-α))
  rw [mul_left_comm,inv_mul_cancel_left₀ (by positivity)]

lemma clipped_square (B : Test 2) (T : ℝ) (ha : 1 < α) (hb : α < 2) (hL : 0 < L) :
    Ordered.Square (Ordered.simplex (intensity 2 α) 1 T) (fun p => clipped B L (p 0)) := by
  have hm := clipped_meas B L
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (clipped_sq B ha hb hL).1
  exact ⟨hm.comp (measurable_pi_apply 0),
    (hi.restrict _).comp_measurePreserving (eval_preserving _ _)⟩

/-- The L² compensated integral of B(s,x)z on marks 0 < z ≤ L. -/
def smallIntegral (hN : SatisfiesMecke N P (intensity 2 α)) (B : Test 2) (T : ℝ)
    (ha : 1 < α) (hb : α < 2) (hL : 0 < L) : Lp ℝ 2 P :=
  (clipped_square B T ha hb hL).variableL2 hN

lemma small_pair (hN : SatisfiesMecke N P (intensity 2 α)) (hB : supported T B)
    (ha : 1 < α) (hb : α < 2) (hl : 0 < l) (hL : 0 < L) :
    ⟪smallIntegral hN B T ha hb hl,smallIntegral hN B T ha hb hL⟫ =
      (B.variance:ℝ) * mass α (min l L) := by
  rw [Ordered.inner_eq_integral, smallIntegral,smallIntegral,
    Ordered.Square.pairing]
  simp_rw [clipped_min]
  refine (eval_integral ((clipped_meas B (min l L)).pow_const 2) ?_).trans
    (clipped_sq B ha hb (lt_min hl hL)).2
  filter_upwards [support_ae hB α] with z hz h
  simp [clipped,hz h]

lemma small_norm (hN : SatisfiesMecke N P (intensity 2 α)) (hB : supported T B)
    (ha : 1 < α) (hb : α < 2) (hL : 0 < L) :
    ‖smallIntegral hN B T ha hb hL‖ ^ 2 = (B.variance:ℝ) * mass α L := by
  simpa only [real_inner_self_eq_norm_sq,min_self] using small_pair hN hB ha hb hL hL

end NonlinearEW.CoupledFirst
