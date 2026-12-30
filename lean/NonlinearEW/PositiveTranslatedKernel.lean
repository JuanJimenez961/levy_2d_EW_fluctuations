import NonlinearEW.PositiveTranslation

/-!
# Absolute-time form of the masked spatial kernel
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

namespace Datum
variable (a : Datum T H V)


def expected := ∫ x, a.test x * evolve a.initial (a.t-a.r) x

def family (τ β L : ℝ) : ℕ → Ordered.Path Plane → ℝ
  | 0 => fun _ => a.expected
  | n+1 => a.fullKernel τ β L n

def localFamily (τ β L : ℝ) :=
  Ordered.maskedSpatialKernel (weight β 0 L) 0 a.profile.val
    (atomChi .free τ (β*L) (a.t-a.r) β) (a.t-a.r) a.test

theorem family_meas (τ β L : ℝ) (n : ℕ) : Measurable (a.family τ β L n) := by
  cases n
  · exact measurable_const
  · exact a.fullKernel_meas _ _ _ _

theorem family_inside (τ β L : ℝ) (n : ℕ) :
    Ordered.Inside (n+1) (Ordered.past a.t) (a.family τ β L (n+1)) := by
  intro p hp i hi
  have hd : descending (n+1) T (clockRow p) := by
    by_contra h
    apply hp
    rw [family,fullKernel,indicator_of_notMem h]
  have ht : (p 0).1 < a.t := by
    by_contra h
    apply hp
    rw [family,fullKernel,indicator_of_mem hd,testHeat,ite_eq_right h,mul_zero,zero_mul,mul_zero]
  exact (descending_inside (show descending (n+1) a.t (clockRow p) from
    ⟨⟨hd.1.1,ht⟩,hd.2⟩) i hi).2

theorem local_mean (τ β L : ℝ) : a.localFamily τ β L 0 0 = a.expected := by
  simp only [localFamily,Ordered.maskedSpatialKernel,atomChi_zero,one_mul,Ordered.spatialKernel,
    Ordered.heatKernel,Ordered.heatProduct,expected]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (a.test x * ·)
    (a.profile_real _ a.duration x))

theorem local_eq {q : Ordered.Path Plane} (h : Translation n a.r p q) (τ β L : ℝ) :
    a.localFamily τ β L (n+1) q = a.fullKernel τ β L n p := by
  rw [localFamily,Ordered.maskedSpatialKernel,spatial_form,fullKernel,band]
  have hd := h.desc a.left a.right
  by_cases hu : descending (n+1) (a.t-a.r) (clockRow q)
  · obtain ⟨hp,hr,ht⟩ := hd.mp hu
    rw [indicator_of_mem hu,indicator_of_mem hp,traceRow_end,h.inner,h.visit,
      h n (Nat.lt_succ_self _),h 0 (Nat.succ_pos _),g,ite_eq_left hr,testHeat,ite_eq_left ht,
      atomChi,h.chi τ (β*L) (a.t-a.r) T β,innerProduct]
    simp only [sub_sub_sub_cancel_right,ENNReal.toReal_mul]
    rw [show (a.profile.val ((p n).1-a.r,(p n).2.1)).toReal =
      evolve a.initial ((p n).1-a.r) (p n).2.1 from
        a.profile_real _ (sub_pos.mpr hr) _]
    ring
  · rw [indicator_of_notMem hu,zero_mul,ENNReal.toReal_zero,mul_zero,mul_zero]
    by_cases hp : descending (n+1) T (clockRow p)
    · rw [indicator_of_mem hp,g,testHeat]
      by_cases hr : a.r < (p n).1
      · have ht : ¬ (p 0).1 < a.t := fun ht => hu (hd.mpr ⟨hp,hr,ht⟩)
        simp [ht]
      · simp [hr]
    · rw [indicator_of_notMem hp]

theorem local_pull (α τ β L : ℝ) (n : ℕ) :
    a.localFamily τ β L (n+1) ∘ (shiftClock α a.r).row (n+1) = a.family τ β L (n+1) :=
  funext fun p => a.local_eq (shiftClock_translation n α a.r p) τ β L

end Datum
end NonlinearEW.Positive
