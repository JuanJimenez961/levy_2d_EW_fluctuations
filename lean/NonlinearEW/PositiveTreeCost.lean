import NonlinearEW.PositiveTree
import NonlinearEW.PositiveRules

/-!
# The exponential tilt for estimates with fixed vertices

The coefficient for a selected subset involves two costs. One uses
only the selected vertices and one uses the whole path. Keeping or
discarding the incoming edge is decided by the minimum gap height
before the next selected vertex.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Chain
open Real

def ee (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp x)

@[simp] theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem ee_add (x y : ℝ) : ee (x+y) = ee x * ee y := by
  rw [ee,ee,ee,Real.exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem ee_mono {x y : ℝ} (h : x ≤ y) : ee x ≤ ee y :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

theorem ee_finite (x : ℝ) : ee x ≠ ∞ := ENNReal.ofReal_ne_top

@[fun_prop] theorem ee_meas : Measurable ee := by unfold ee; fun_prop

def full : Bits := fun _ => true

def price (τ a u : ℝ) := ee ((1/2 - 2/τ)*a - u/2)

def openPrice (τ : ℝ) (n : ℕ) (p : Path) (s : Bits) :=
  price τ (cost n p s) (cost n p full)

def tiedPrice (τ : ℝ) (n : ℕ) (p : Path) (s : Bits) :=
  price τ (pinned n p s) (pinned n p full)

variable {n : ℕ} {s : Bits} {p : Path} {τ b : ℝ}

theorem openPrice_small (hτ : 0 < τ) (ht : τ ≤ 2) (hb : 0 ≤ b)
    (hs : b ≤ cost n p s) (hu : 0 ≤ cost n p full) :
    openPrice τ n p s ≤ ee (-(b / τ)) := by
  apply ee_mono
  have h : 1/2 ≤ 1/τ := by
    rw [div_le_div_iff₀ (by norm_num) hτ]
    linarith
  have ha : 1/2 - 2/τ ≤ -(1/τ) := by
    rw [show (2:ℝ)/τ = 2*(1/τ) by ring]
    linarith
  calc
    _ ≤ -(1/τ) * cost n p s - cost n p full / 2 := by gcongr; exact hb.trans hs
    _ ≤ -(1/τ) * b := (sub_le_self _ (div_nonneg hu (by norm_num))).trans
      (mul_le_mul_of_nonpos_left hs (by exact neg_nonpos.mpr (by positivity)))
    _ = _ := by ring

theorem openPrice_fixed (τ : ℝ) (n : ℕ) (p : Path) (hs : s 0 = true) :
    openPrice τ (n+1) p s =
      ee (-2 * (p 0).2 / τ) * tiedPrice τ n (rest p) (rest s) := by
  unfold openPrice tiedPrice price pinned
  rw [cost,cost,ite_eq_left hs, show full 0 = true by rfl, ite_eq_left rfl,
    show rest full = full by rfl, ← ee_add]
  congr 1
  ring

theorem openPrice_free (τ : ℝ) (n : ℕ) (p : Path) (hs : s 0 = false) :
    openPrice τ (n+1) p s =
      ee (-(p 0).2 / 2) * ee (incoming n (rest p) full / 2) *
        openPrice τ n (rest p) (rest s) := by
  unfold openPrice price
  simp only [cost,hs,Bool.false_eq_true,↓reduceIte,show full 0 = true by rfl,
    show rest full = full by rfl,← ee_add]
  congr 1
  ring

theorem tiedPrice_cut (τ : ℝ) (n : ℕ) (p : Path)
    (hs : incoming (n+1) p s = (p 0).1) :
    tiedPrice τ (n+1) p s =
      ee (2 * (p 0).1 / τ) * openPrice τ (n+1) p s := by
  unfold tiedPrice openPrice price pinned
  rw [hs,show incoming (n+1) p full = (p 0).1 by simp [incoming,full],← ee_add]
  congr 1
  ring

theorem tiedPrice_keep (τ : ℝ) (n : ℕ) (p : Path) (hs : s 0 = false)
    (hi : incoming (n+1) p s = incoming n (rest p) (rest s)) :
    tiedPrice τ (n+1) p s =
      ee (-(p 0).2 / 2) * ee ((p 0).1 / 2) * tiedPrice τ n (rest p) (rest s) := by
  unfold tiedPrice price pinned
  rw [hi,show incoming (n+1) p full = (p 0).1 by simp [incoming,full]]
  simp only [cost,hs,Bool.false_eq_true,↓reduceIte,show full 0 = true by rfl,
    show rest full = full by rfl,← ee_add]
  congr 1
  ring

theorem incoming_options (n : ℕ) (p : Path) (hs : s 0 = false) :
    (picked n (rest s) ∧ incoming (n+1) p s = (p 0).1) ∨
    incoming (n+1) p s = incoming n (rest p) (rest s) := by
  cases hp : picked n (rest s)
  · right
    simp [incoming,hs,hp,incoming_empty _ hp]
  · rcases le_total (p 0).1 (incoming n (rest p) (rest s)) with h | h
    · exact .inl ⟨rfl,by simp [incoming,hs,hp,min_eq_left h]⟩
    · right
      simp [incoming,hs,hp,min_eq_right h]

end Chain
end NonlinearEW.Positive
