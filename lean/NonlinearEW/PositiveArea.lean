import NonlinearEW.PositiveStrictEnergy
import NonlinearEW.PositiveNormal
import NonlinearEW.OrderedLocal

/-!
# Endpoint energy and one strict time interval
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

structure Setup (α β κ L b : ℝ) : Prop where
  lower : 0 ≤ α
  upper : α < 2
  beta : 0 < β
  strength : 0 ≤ κ
  coupling : α * β ^ α = κ * (2-α)^2
  cap : 1 ≤ β*L
  margin : 0 ≤ b

structure Control (t : ℝ) (B : ℝ × Plane → ℝ) (H U : ℝ) : Prop where
  meas : Measurable B
  bound : 0 ≤ H
  energy : 0 ≤ U
  size : ∀ q : ℝ × Plane, q.1 ∈ Set.Ioo 0 t → |B q| ≤ H
  slice : ∀ s ∈ Set.Ioo 0 t, sliceSquare B s ≤ ENNReal.ofReal U

structure Slab (t l r : ℝ) : Prop where
  left : 0 ≤ l
  order : l ≤ r
  right : r ≤ t

theorem Setup.tau (h : Setup α β κ L b) : 0 < 2-α := sub_pos.mpr h.upper

theorem Setup.cap_pos (h : Setup α β κ L b) : 0 < β*L := zero_lt_one.trans_le h.cap

theorem Setup.z_nn (h : Setup α β κ L b) : 0 ≤ zParam κ (β*L) (2-α) :=
  div_nonneg (mul_nonneg h.strength (Real.rpow_nonneg h.cap_pos.le _)) (by positivity)

theorem Setup.mass_nn (h : Setup α β κ L b) (n : ℕ) : 0 ≤ strictMass n κ (β*L) (2-α) b :=
  strictMass_nonneg n h.strength h.cap_pos h.tau.le _

theorem Setup.gap_width (_h : Setup α β κ L b) (n : ℕ) :
    0 ≤ (n:ℝ) * fromLog (2-α) 1 b :=
  mul_nonneg (Nat.cast_nonneg _) (fromLog_pos zero_lt_one _ _).le

theorem Slab.subset (a : Slab t l r) : Set.Ioo l r ⊆ Set.Ioo 0 t :=
  Set.Ioo_subset_Ioo a.left a.right

theorem Control.point (g : Control t B H U) (a : Slab t l r)
    (q : ℝ × Plane) (hq : q.1 ∈ Set.Ioo l r) : ‖B q‖ₑ ≤ ENNReal.ofReal H := by
  rw [← ofReal_norm,Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (g.size _ (a.subset hq))

def area (B : ℝ × Plane → ℝ) (l r : ℝ) :=
  (∫⁻ s in Set.Ioo l r, sliceSquare B s).toReal

theorem area_nn (B : ℝ × Plane → ℝ) (l r : ℝ) : 0 ≤ area B l r :=
  ENNReal.toReal_nonneg

theorem Control.raw_le (g : Control t B H U) (hl : 0 ≤ l) (hr : r ≤ t) :
    (∫⁻ s in Set.Ioo l r, sliceSquare B s) ≤
      ENNReal.ofReal U * ENNReal.ofReal (r-l) := by
  rw [← Real.volume_Ioo,← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioo fun s hs =>
    g.slice s (Set.Ioo_subset_Ioo hl hr hs)

theorem Control.raw_finite (g : Control t B H U) (hl : 0 ≤ l) (hr : r ≤ t) :
    (∫⁻ s in Set.Ioo l r, sliceSquare B s) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (g.raw_le hl hr)

theorem Control.ofReal_area (g : Control t B H U) (hl : 0 ≤ l) (hr : r ≤ t) :
    ENNReal.ofReal (area B l r) = ∫⁻ s in Set.Ioo l r, sliceSquare B s :=
  ENNReal.ofReal_toReal (g.raw_finite hl hr)

theorem Control.area_le (g : Control t B H U) (a : Slab t l r) :
    area B l r ≤ U * (r-l) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (g.raw_le a.left a.right)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal g.energy,
    ENNReal.toReal_ofReal (sub_nonneg.mpr a.order)] at h

theorem Control.area_split (g : Control t B H U) (a : Slab t l r) {s : ℝ}
    (h₁ : l ≤ s) (h₂ : s ≤ r) :
    area B l r = area B l s + area B s r := by
  have hd : Disjoint (Set.Ioo l s) (Set.Ioo s r) :=
    Set.disjoint_left.mpr fun _ h h' => lt_asymm h.2 h'.1
  have he : (Set.Ioo l s ∪ Set.Ioo s r) =ᵐ[volume] Set.Ioo l r := by
    filter_upwards [(show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ s from
      ae_iff.mpr (by simp))] with x hx
    simp only [Set.mem_union,Set.mem_Ioo]
    rcases lt_or_gt_of_ne hx with h|h
    · simp [h,not_lt.mpr h.le,h.trans_le h₂]
    · simp [h,not_lt.mpr h.le,h₁.trans_lt h]
  unfold area
  rw [← Measure.restrict_congr_set he,lintegral_union measurableSet_Ioo hd,
    ENNReal.toReal_add (g.raw_finite a.left (h₂.trans a.right))
      (g.raw_finite (a.left.trans h₁) a.right)]

theorem Control.area_loss (g : Control t B H U) (a : Slab t l r)
    {w : ℝ} (hw : 0 ≤ w) :
    area B l r - U * w ≤ area B (l+w) r := by
  have hl : l ≤ l+w := le_add_of_nonneg_right hw
  by_cases hr : l+w ≤ r
  · have h := g.area_le (show Slab t l (l+w) from ⟨a.left,hl,hr.trans a.right⟩)
    rw [g.area_split a hl hr]
    linarith
  · have h := (g.area_le a).trans
      (mul_le_mul_of_nonneg_left (show r-l ≤ w by linarith) g.energy)
    exact (sub_nonpos.mpr h).trans (area_nn _ _ _)

end NonlinearEW.Positive
