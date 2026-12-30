import NonlinearEW.PositiveGrid

/-!
# Variance, fourth moment, and Wasserstein estimates for a finite restriction
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal


def restricted (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] (ω : Ω) :=
  ∑ j : Fin J, part hN h g ht m j ω

def strips (m J : ℕ) (τ b : ℝ) := (J:ℝ) * (m * fromLog τ 1 b)

def fourthCost (m J : ℕ) (κ M τ b t H U : ℝ) :=
  t * U * coefficient m κ M τ b *
    (1920^m * (U * (t / J) * coefficient m κ M τ b + fixedUpper κ M τ b H m / (κ*τ)))

theorem restricted_centered (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    Centered P (restricted hN h g ht m J) :=
  Centered.sum _ fun j _ => part_centered hN h g ht m j

theorem restricted_v (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    Normal.v P (restricted hN h g ht m J) =
      ∑ j : Fin J, Normal.v P (part hN h g ht m j) :=
  (Centered.sums_indep (part_centered hN h g ht m)
    (parts_independent hN h g ht m J) Finset.univ).1

theorem restricted_variance (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    (area B 0 t - U * strips m J (2-α) b) * coefficient m κ (β*L) (2-α) b ≤
      Normal.v P (restricted hN h g ht m J) ∧
    Normal.v P (restricted hN h g ht m J) ≤ area B 0 t * coefficient m κ (β*L) (2-α) b := by
  rw [restricted_v]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    (part_v hN h g ht m (J:=J) j).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    (part_v hN h g ht m (J:=J) j).2
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,g.area_sum ht,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm (J:ℝ)] at h₁
  rw [← Finset.sum_mul,g.area_sum ht] at h₂
  exact ⟨h₁,h₂⟩

theorem restricted_upper (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    Normal.v P (restricted hN h g ht m J) ≤ t * U * coefficient m κ (β*L) (2-α) b := by
  refine (restricted_variance hN h g ht m J).2.trans
    (mul_le_mul_of_nonneg_right ?_ (h.coeff_nn _))
  simpa only [sub_zero,mul_comm U t] using g.area_le (show Slab t 0 t from ⟨le_rfl,ht,le_rfl⟩)

theorem restricted_fourth_sum (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    (∑ j : Fin J, q P (part hN h g ht m j)) ≤ fourthCost m J κ (β*L) (2-α) b t H U := by
  have hu := g.energy
  have hk := h.strength
  have hτ := h.tau
  have hc := h.coeff_nn m
  have hf := h.fixedUpper_nn H m
  refine (sum_le_sum (s := Finset.univ) fun j _ => part_q hN h g ht m j).trans ?_
  rw [← Finset.sum_mul,← restricted_v]
  exact mul_le_mul_of_nonneg_right (restricted_upper hN h g ht m J) (by positivity)

theorem restricted_fourth (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    q P (restricted hN h g ht m J) ≤
      3*(Normal.v P (restricted hN h g ht m J))^2 +
        fourthCost m J κ (β*L) (2-α) b t H U := by
  rw [restricted_v]
  exact (Centered.sums_indep (part_centered hN h g ht m)
    (parts_independent hN h g ht m J) Finset.univ).2.trans
    (add_le_add_right (restricted_fourth_sum hN h g ht m J) _)

theorem restricted_normal (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J]
    {ε : ℝ} (hε : 0 < ε) (hQ : fourthCost m J κ (β*L) (2-α) b t H U ≤ ε^4)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (restricted hN h g ht m J ω) ∂P) -
        target (Real.sqrt (Normal.v P (restricted hN h g ht m J))) f| ≤ normalConstant*ε := by
  rw [restricted_v]
  exact Normal.compare Finset.univ (part_centered hN h g ht m)
    (parts_independent hN h g ht m J) hf hε ((restricted_fourth_sum hN h g ht m J).trans hQ)

end NonlinearEW.Positive
