import NonlinearEW.CoupledBlockVariance

/-!
# Joint normal approximation for the restricted field and its driving noise

The two summands use the same random measure. Different time cells are
independent, and the fourth moment of a cell needs no independence between
its field and noise components.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.Positive.Normal
attribute [local irreducible] StablePAM.heat
variable {α β κ L b t l r H U H' U' H'' U'' : ℝ}
    {B F : ℝ × Plane → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α))

namespace CoupledBlock
variable (h : Setup α β κ L b) (gB : Control t B H U) (gF : Control t F H' U')

include h in
lemma coefficient_mono {k m : ℕ} (hm : k ≤ m) :
    coefficient k κ (β*L) (2-α) b ≤ coefficient m κ (β*L) (2-α) b :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hm) fun i _ _ => h.mass_nn i) (mul_nonneg h.strength h.tau.le)

include h in
lemma fourthCost_mono (ht : 0 ≤ t) (hu : 0 ≤ U) (H : ℝ) {k m : ℕ} (J : ℕ) (hm : k ≤ m) :
    fourthCost k J κ (β*L) (2-α) b t H U ≤ fourthCost m J κ (β*L) (2-α) b t H U := by
  have hc := coefficient_mono h hm
  have hk := h.strength
  have hτ := h.tau
  have hn := h.coeff_nn k
  have hn' := h.coeff_nn m
  have hf := h.fixedUpper_nn H k
  have hf' := h.fixedUpper_nn H m
  unfold fourthCost
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) hm)
      (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
        (div_le_div_of_nonneg_right (h.fixedUpper_mono H hm) (by positivity)))
      (by positivity) (by positivity)) (by positivity) (by positivity)

lemma fourth_sum (ht : 0 ≤ t) (m J : ℕ) [NeZero J] (hm : 1 ≤ m) :
    (∑ j : Fin J, Normal.q P (fun ω => part hN h gB ht m j ω + part hN h gF ht 1 j ω)) ≤
      8 * (fourthCost m J κ (β*L) (2-α) b t H U +
        fourthCost m J κ (β*L) (2-α) b t H' U') := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    (part_centered hN h gB ht m j).q_add (part_centered hN h gF ht 1 j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (restricted_fourth_sum hN h gB ht m J)
    ((restricted_fourth_sum hN h gF ht 1 J).trans (fourthCost_mono h ht gF.energy _ J hm)))
    (by norm_num)

lemma eighth_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    8 * ((a*s)^4 + (b*s)^4) ≤ (2*(a+b)*s)^4 := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg ha hs)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hs) 4
  have h₂ := pow_le_pow_left₀ (mul_nonneg hb hs)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hs) 4
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  ring

lemma normal (ht : 0 ≤ t) (m J : ℕ) [NeZero J] (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hQ : 8 * (fourthCost m J κ (β*L) (2-α) b t H U +
      fourthCost m J κ (β*L) (2-α) b t H' U') ≤ ε^4)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (restricted hN h gB ht m J ω + restricted hN h gF ht 1 J ω) ∂P) -
      target (Real.sqrt (Normal.v P
        (fun ω => restricted hN h gB ht m J ω + restricted hN h gF ht 1 J ω))) f| ≤
        normalConstant * ε := by
  rw [variance_sum]
  unfold restricted
  simp_rw [← Finset.sum_add_distrib]
  exact Normal.compare Finset.univ (centered hN h gB gF ht m) (independent hN h gB gF ht m J)
    hf hε ((fourth_sum hN h gB gF ht m J hm).trans hQ)

end CoupledBlock

variable {G ρ q K A D E c₀ : ℝ} {x : Mesh q A D E}
    (h : Setup α β κ L (x.margin (2-α))) (gB : Control t B H U) (gF : Control t F H' U')
    (gBF : Control t (fun a => B a + F a) H'' U'')
    (y : Tuned x G ρ (β*L) t K c₀ κ (2-α))

include y in
theorem CoupledBlock.orders : 1 ≤ x.orders (2-α) :=
  Nat.ceil_pos.mpr (mul_pos x.c_pos (zero_lt_one.trans_le y.log))

theorem coupled_centered :
    Centered P (fun ω => tunedSum hN h gB y ω +
      restricted hN h gF y.region.horizon.le 1 (x.cells (2-α)) ω) :=
  (tuned_centered hN h gB y).add (restricted_centered hN h gF _ _ _)

include gBF in
theorem coupled_tuned_variance :
    Normal.v P (fun ω => tunedSum hN h gB y ω +
      restricted hN h gF y.region.horizon.le 1 (x.cells (2-α)) ω) =
      Normal.v P (tunedSum hN h gB y) + coefficient 1 κ (β*L) (2-α) (x.margin (2-α)) *
        (area (fun a => B a + F a) 0 t - area B 0 t) :=
  coupled_variance hN h gB gF gBF _ _ _ (CoupledBlock.orders y)

theorem coupled_normal {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (tunedSum hN h gB y ω +
        restricted hN h gF y.region.horizon.le 1 (x.cells (2-α)) ω) ∂P) -
      target (Real.sqrt (Normal.v P (fun ω => tunedSum hN h gB y ω +
        restricted hN h gF y.region.horizon.le 1 (x.cells (2-α)) ω))) f| ≤
      normalConstant * (2 * (costFactor G ρ t H U c₀ + costFactor G ρ t H' U' c₀)) * (2-α)^E := by
  have hp := costFactor_pos G ρ t H U c₀
  have hp' := costFactor_pos G ρ t H' U' c₀
  have hs := Real.rpow_pos_of_pos h.tau E
  rw [mul_assoc normalConstant]
  refine CoupledBlock.normal hN h gB gF _ _ _ (CoupledBlock.orders y) (by positivity) ?_ hf
  exact (mul_le_mul_of_nonneg_left (add_le_add (y.fourthCost gB.energy H)
    (y.fourthCost gF.energy H')) (by norm_num : (0:ℝ) ≤ 8)).trans
      (CoupledBlock.eighth_le hp.le hp'.le hs.le)

end NonlinearEW.Positive
