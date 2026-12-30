import NonlinearEW.CellLaw

/-!
# Nonnegative log-convex observations of exponential coordinates

Zeros are allowed. The geometric inequality is preserved by sums and
products, including those arising from repeated visits to a single cell.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open Prekopa
variable {n : ℕ} {f g : Vec n → ℝ}

lemma holder_two {a b c d p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 < p) (hq : 0 < q) (hw : p+q=1) :
    a^p * b^q + c^p * d^q ≤ (a+c)^p * (b+d)^q := by
  rcases (add_nonneg ha hc).eq_or_lt with h|hu
  · have e : a=0 := by linarith
    have e' : c=0 := by linarith
    simp [e,e',Real.zero_rpow hp.ne']
  rcases (add_nonneg hb hd).eq_or_lt with h|hv
  · have e : b=0 := by linarith
    have e' : d=0 := by linarith
    simp [e,e',Real.zero_rpow hq.ne']
  apply (div_le_one (by positivity : 0 < (a+c)^p * (b+d)^q)).mp
  rw [add_div, mul_div_mul_comm, mul_div_mul_comm (c^p),
    ← Real.div_rpow ha hu.le, ← Real.div_rpow hb hv.le, ← Real.div_rpow hc hu.le,
    ← Real.div_rpow hd hv.le]
  refine (add_le_add
    (Real.geom_mean_le_arith_mean2_weighted hp.le hq.le (by positivity) (by positivity) hw)
    (Real.geom_mean_le_arith_mean2_weighted hp.le hq.le (by positivity) (by positivity) hw)).trans ?_
  calc
    _ = p*((a+c)/(a+c))+q*((b+d)/(b+d)) := by simp only [add_div]; ring
    _ ≤ 1 := by rw [div_self hu.ne',div_self hv.ne',mul_one,mul_one, hw]

lemma convex_dom (n : ℕ) : Convex ℝ (orthant n) := by
  intro x hx y hy p q hp hq hw
  exact mem_orthant.mpr fun i => convex_Ioi (0:ℝ)
    (mem_orthant.mp hx i) (mem_orthant.mp hy i) hp hq hw

structure Geometric (f : Vec n → ℝ) : Prop where
  cont : ContinuousOn f (orthant n)
  nn : ∀ x ∈ orthant n, 0 ≤ f x
  geom : ∀ x ∈ orthant n, ∀ y ∈ orthant n, ∀ p q : ℝ, 0 < p → 0 < q → p+q=1 →
    f (p • x + q • y) ≤ f x ^ p * f y ^ q

namespace Geometric

theorem convex (hf : Geometric f) : ConvexOn ℝ (orthant n) f := by
  refine ⟨convex_dom n,?_⟩
  intro x hx y hy p q hp hq hw
  rcases hp.eq_or_lt with e|hp'
  · simp [← e] at hw
    simp [← e,hw]
  rcases hq.eq_or_lt with e|hq'
  · simp [← e] at hw
    simp [← e,hw]
  exact (hf.geom x hx y hy p q hp' hq' hw).trans
    (Real.geom_mean_le_arith_mean2_weighted hp hq (hf.nn _ hx) (hf.nn _ hy) hw)

theorem constant {c : ℝ} (hc : 0 ≤ c) : Geometric (n:=n) (fun _ => c) := by
  refine ⟨continuousOn_const,fun _ _ => hc, ?_⟩
  intro _ _ _ _ p q hp hq hw
  rcases hc.eq_or_lt with he|hp'
  · simp [← he,Real.zero_rpow hp.ne']
  rw [← Real.rpow_add hp', hw, Real.rpow_one]

theorem add (hf : Geometric f) (hg : Geometric g) :
    Geometric (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, fun x hx => add_nonneg (hf.nn x hx) (hg.nn x hx), ?_⟩
  intro x hx y hy p q hp hq hw
  exact (add_le_add (hf.geom x hx y hy p q hp hq hw) (hg.geom x hx y hy p q hp hq hw)).trans
    (holder_two (hf.nn _ hx) (hf.nn _ hy) (hg.nn _ hx) (hg.nn _ hy) hp hq hw)

theorem mul (hf : Geometric f) (hg : Geometric g) :
    Geometric (fun x => f x * g x) := by
  refine ⟨hf.cont.mul hg.cont, fun x hx => mul_nonneg (hf.nn x hx) (hg.nn x hx), ?_⟩
  intro x hx y hy p q hp hq hw
  have hxy := convex_dom n hx hy hp.le hq.le hw
  rw [Real.mul_rpow (hf.nn _ hx) (hg.nn _ hx), Real.mul_rpow (hf.nn _ hy) (hg.nn _ hy),
    mul_mul_mul_comm (f x ^ p)]
  exact mul_le_mul (hf.geom x hx y hy p q hp hq hw) (hg.geom x hx y hy p q hp hq hw)
    (hg.nn _ hxy) ((hf.nn _ hxy).trans (hf.geom x hx y hy p q hp hq hw))

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Vec n → ℝ}
    (h : ∀ i ∈ s, Geometric (F i)) : Geometric (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (n:=n) le_rfl (c:=0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → Vec n → ℝ}
    (h : ∀ i ∈ s, Geometric (F i)) : Geometric (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (n:=n) zero_le_one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Geometric
end NonlinearEW.Cells
