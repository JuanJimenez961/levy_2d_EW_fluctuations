import NonlinearEW.SteinMarks

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

variable {d : ℕ} {α l M : ℝ}

/-- Integrable envelopes for the quadratic and cubic terms at small marks. -/
def part (B : Test d) (α l : ℝ) (n : ℕ) :=
  product (fun t => (B.val t)^2) (low α l n)

def tail (B : Test d) (α : ℝ) := product (fun t => |B.val t|) (high α)

def rest (B : Test d) (α l M : ℝ) (z : Atom (Fin d → ℝ)) :=
  factor B.variance * (part B α l 2 z + M * part B α (cutoff α) 3 z + 2 * tail B α z)

theorem small_nonneg (ha : 1<α) (h₂ : α<2) (l : ℝ) (n : ℕ) (z : ℝ) : 0 ≤ low α l n z :=
  by
    unfold low
    apply indicator_nonneg
    intro s hs
    exact pow_nonneg (mul_nonneg (noiseScale_pos ha h₂).le hs.1.le) _

theorem jump (B : Test d) (ha : 1<α) (h₂ : α<2) (hl : 0<l)
    (hle : l≤cutoff α) (hM : ∀ t, |B.val t| ≤ M) (hv : 0<B.variance)
    (F D : ℝ → ℝ) (hF : ∀ x, |F x| ≤ factor B.variance)
    (hD : ∀ x, |D x| ≤ factor B.variance)
    (hT : ∀ x z, |F (x+z)-F x-z*D x| ≤ factor B.variance*z^2)
    (z : Atom (Fin d → ℝ)) (x : ℝ) :
    |part B α (cutoff α) 2 z * D x -
      Joint.mark B α l z * (F (x+Joint.mark B α l z)-F x)| ≤ rest B α l M z := by
  let t := (z.1,z.2.1)
  let s := z.2.2
  let u := noiseScale α * s
  let q := noiseScale α * B.val t * s
  let c := factor B.variance
  have hc : 0<c := factor_pos hv
  have hs := noiseScale_pos ha h₂
  have ht : 0 ≤ M := (abs_nonneg _).trans (hM t)
  change |B.val t ^ 2 * low α (cutoff α) 2 s * D x -
     (noiseScale α * B.val t * (Ioi l).indicator id s) *
      (F (x+noiseScale α * B.val t * (Ioi l).indicator id s) - F x)| ≤
    c * (B.val t ^ 2 * low α l 2 s + M * (B.val t ^ 2 * low α (cutoff α) 3 s) +
      2 * (|B.val t| * high α s))
  have hq : q = B.val t * u := by unfold q u; ring
  rcases le_or_gt s l with h|h
  · have he : low α (cutoff α) 2 s = low α l 2 s := by
      by_cases hp : 0<s
      · exact (indicator_of_mem (show s ∈ Ioc 0 (cutoff α) from ⟨hp,h.trans hle⟩)
          _).trans (indicator_of_mem (show s ∈ Ioc 0 l from ⟨hp,h⟩) (fun z => (noiseScale α*z)^2)).symm
      simp [low,hp]
    rw [he,indicator_of_notMem (show s ∉ Ioi l from not_lt.mpr h),
      high,indicator_of_notMem (show s ∉ Ioi (cutoff α) from not_lt.mpr (h.trans hle))]
    simp only [mul_zero,zero_mul,sub_zero,add_zero,abs_mul]
    have hn := small_nonneg ha h₂ l 2 s
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg hn]
    have hn' := small_nonneg ha h₂ (cutoff α) 3 s
    exact (mul_le_mul_of_nonneg_left (hD x) (by positivity)).trans
      (by rw [mul_comm _ (factor _)]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le)
  have hp := hl.trans h
  have hu := mul_pos hs hp
  rw [indicator_of_mem (show s ∈ Ioi l from h),id_eq]
  unfold low
  rw [
    indicator_of_notMem (show s ∉ Ioc 0 l from fun hm => h.not_ge hm.2)]
  rcases le_or_gt s (cutoff α) with h₁|h₁
  · have hi : s ∈ Ioc 0 (cutoff α) := ⟨hp,h₁⟩
    simp only [indicator_of_mem hi,high,
      indicator_of_notMem (show s ∉ Ioi (cutoff α) from not_lt.mpr h₁),mul_zero,zero_add,add_zero]
    change |B.val t ^ 2 * u^2 * D x - q * (F (x+q)-F x)| ≤ c * (M*(B.val t^2 * u^3))
    rw [show B.val t ^ 2 * u^2 * D x - q * (F (x+q)-F x) =
      -q * (F (x+q)-F x-q*D x) by rw [hq]; ring,abs_mul,abs_neg]
    apply (mul_le_mul_of_nonneg_left (hT x q) (abs_nonneg q)).trans
    have hu' : 0<u := hu
    rw [hq,abs_mul,abs_of_pos hu']
    convert! mul_le_mul_of_nonneg_right (hM t)
      (show 0 ≤ c * (B.val t)^2 * u^3 by positivity) using 1 <;> unfold c <;> ring
  have hi : s ∉ Ioc 0 (cutoff α) := fun h => h₁.not_ge h.2
  simp only [indicator_of_notMem hi, high,
    indicator_of_mem (show s ∈ Ioi (cutoff α) from h₁),mul_zero,zero_mul,zero_sub,
    zero_add,abs_neg,abs_mul,abs_of_pos hs, abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hF _) (hF _)))
    (by positivity)).trans
  unfold c
  exact le_of_eq (by ring)
end Stein
end NonlinearEW
