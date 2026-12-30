import NonlinearEW.SharpSecondPower

/-!
# A common bound for both orientations of the ordered heat kernel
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

lemma phi_bound (r : SpaceTime 2) : |D.phi r| ≤ D.bound := by
  unfold Flat.Probe.phi
  split
  next hr => exact evolve_bound D.measurable D.bounded (sub_pos.mpr hr.2) _
  · simpa using bound_nn D

lemma q_bound (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (b : ℝ) (z : Z) :
    |q D α a b z| ≤ D.bound * mark α a b z.2.2 := by
  have h := mark_nn hα h₂ ha b z.2.2
  rw [q,Stein.product,abs_mul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (phi_bound D _) h

lemma q_enorm (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (b : ℝ) (z : Z) :
    ‖q D α a b z‖ₑ ≤ ENNReal.ofReal D.bound * weight (noiseScale α) a b z.2.2 := by
  rw [← mark_enorm hα h₂ ha,Real.eNorm_eq_ofReal (mark_nn hα h₂ ha b z.2.2),
    ← ENNReal.ofReal_mul (bound_nn D),Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (q_bound D hα h₂ ha b z)

lemma weight_scale (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (a b z : ℝ) :
    weight β a b z =
      ENNReal.ofReal (fluctScale α β) * weight (noiseScale α) a b z := by
  have hs := fluctScale_pos hα h₂ hβ
  have hn : β / fluctScale α β = noiseScale α := normalized_coupling hα h₂ hβ
  unfold weight
  by_cases hz : z ∈ Ioc a b
  · simp only [indicator_of_mem hz,← ENNReal.ofReal_mul hs.le,← hn,← mul_assoc,
      mul_div_cancel₀ _ hs.ne']
  · simp [hz]

def reverseTime (T : ℝ) (z : Z) : Z := (T-z.1,z.2)

lemma reverse_preserving (α T : ℝ) :
    MeasurePreserving (reverseTime T) (intensity 2 α) (intensity 2 α) :=
  (volume.measurePreserving_sub_left T).prod
    (MeasurePreserving.id ((volume : Measure (Space 2)).prod (levyMeasure α)))

/-- Each section is bounded by an ordinary backward heat link after a
measure-preserving change of time which does not affect the mark. -/
def Side (α β a b : ℝ) (z : Z) (g : Z → ℝ) : Prop :=
  ∃ (τ : Z → Z) (r : SpaceTime 2),
    MeasurePreserving τ (intensity 2 α) (intensity 2 α) ∧
    (∀ y, (τ y).2.2 = y.2.2) ∧ r.1 ∈ Icc 0 D.t ∧
    ∀ y, ‖g y‖ₑ ≤ ENNReal.ofReal (D.bound * mark α a b z.2.2) *
      link heat (weight β a b) 0 r (τ y)

lemma zero_side (α β a b : ℝ) (z : Z) {g : Z → ℝ} (hg : ∀ y, g y = 0) :
    Side D α β a b z g :=
  ⟨id,(0,0),MeasurePreserving.id _,fun _ => rfl,⟨le_rfl,D.ht.le⟩,fun y => by simp [hg]⟩

lemma row_side (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) (β b : ℝ) (z : Z) :
    Side D α β a b z (K D α β a b z) := by
  by_cases hz : z.1 ∈ Ioo 0 D.t
  · refine ⟨id,(z.1,z.2.1),MeasurePreserving.id _,fun _ => rfl,⟨hz.1.le,hz.2.le⟩,?_⟩
    intro y
    rw [K,eNorm_mul,Real.eNorm_eq_ofReal_abs (q _ _ _ _ _),
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (q_bound D hα h₂ ha b z)) ENNReal.ofReal_toReal_le
  · exact zero_side D α β a b z fun y => by simp [K,q,Stein.product,Flat.Probe.phi,hz]

lemma col_side (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a) (b : ℝ) (z : Z) :
    Side D α β a b z (fun y => K D α β a b y z) := by
  by_cases hz : z.1 ∈ Ioo 0 D.t
  · refine ⟨reverseTime D.t,(D.t-z.1,z.2.1),reverse_preserving α D.t,fun _ => rfl,
      ⟨(sub_pos.mpr hz.2).le,sub_le_self _ hz.1.le⟩,?_⟩
    intro y
    by_cases hy : y.1 ∈ Ioo 0 D.t
    · by_cases h : z.1 < y.1
      · have h' : 0 < D.t-y.1 ∧ D.t-y.1 < D.t-z.1 :=
          ⟨sub_pos.mpr hy.2,sub_lt_sub_left h D.t⟩
        dsimp only
        rw [K,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        refine (mul_le_mul' (q_enorm D hα h₂ ha b y) ENNReal.ofReal_toReal_le).trans_eq ?_
        simp only [reverseTime,link,ite_eq_left (And.intro hz.1 h),ite_eq_left h',
          sub_sub_sub_cancel_left,heat_comm (y.1-z.1) y.2.1 z.2.1,
          weight_scale hα h₂ hβ,ENNReal.ofReal_mul (bound_nn D)]
        rw [← Real.eNorm_eq_ofReal (mark_nn hα h₂ ha b z.2.2),mark_enorm hα h₂ ha]
        ring
      · simp [K_before D α β a b y z (le_of_not_gt h)]
    · simp [K,q,Stein.product,Flat.Probe.phi,hy]
  · refine zero_side D α β a b z ?_
    intro y
    by_cases hy : y.1 ∈ Ioo 0 D.t
    · have h : ¬ (0 < z.1 ∧ z.1 < y.1) := fun h => hz ⟨h.1,h.2.trans hy.2⟩
      simp [K,link,h]
    · simp [K,q,Stein.product,Flat.Probe.phi,hy]

end NonlinearEW.Sharp
