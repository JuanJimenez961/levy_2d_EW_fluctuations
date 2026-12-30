import NonlinearEW.PositiveWeighted

/-!
# Simultaneous signed spatial observations

The start times and both end functions may vary across observations.
The measurements and their comparison chaos all use the same noise.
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

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}

namespace Observations
variable (a : ι → Input T H V) (c : ι → ℝ)


def data (j : ι × Bool) := (a j.1).component j.2
def signs (j : ι × Bool) := if j.2 then c j.1 else -c j.1

def kernel := assembly (fun j => (a j).factor) c
def energy := ∫ q, kernel a c q ^ 2
def expected := ∑ i, c i * (a i).expected

def X (N : Kernel Ω (Atom Plane)) (α β : ℝ) (ω : Ω) :=
  ∑ i, c i * (a i).X N α β ω

omit [Fintype ι] in
theorem ready_input (r : Ready x α β κ L T G ρ K c₀) (i : ι) :
    Ordered.AdmissibleData α β L ((a i).t-(a i).r) T κ G :=
  r.sample ((a i).component true)

def Y (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) (ω : Ω) :=
  ∑ i, c i * (a i).Y hN (ready_input a r i) ω

def centered (P : Measure Ω) (X : Ω → ℝ) (z : ℝ) (ω : Ω) :=
  (X ω - (∫ ω, X ω ∂P)) / z

theorem signs_sum : (∑ j, |signs c j|) = 2 * ∑ i, |c i| := by
  simp [Fintype.sum_prod_type,signs,two_mul,Finset.sum_add_distrib]

theorem signs_bound {R : ℝ} (hc : ∑ i, |c i| ≤ R) : ∑ j, |signs c j| ≤ 2*R := by
  rw [signs_sum]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem kernel_split : kernel a c = assembly (fun j => (data a j).factor) (signs c) := by
  funext q
  rw [kernel,assembly,assembly,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by
    rw [Fintype.sum_bool,(a i).factor_split]
    simp [signs,data,sub_eq_add_neg,mul_add]

theorem X_int (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) : Integrable (X a c N α β) P :=
  integrable_finsetSum _ fun i _ => ((a i).X_int hN ha ha' hβ).const_mul _

theorem X_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    (∫ ω, X a c N α β ω ∂P) = expected a c := by
  unfold X
  rw [integral_finsetSum _ (fun i _ => ((a i).X_int hN ha ha' hβ).const_mul _)]
  exact sum_congr rfl fun i _ => by
    rw [integral_const_mul,(a i).X_mean hN ha ha' hβ]

theorem Y_mem (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) : MemLp (Y a c hN r) 2 P :=
  memLp_finsetSum _ fun i _ => ((a i).Y_mem hN (ready_input a r i)).const_mul _

theorem Y_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) :
    (∫ ω, Y a c hN r ω ∂P) = expected a c := by
  have hi (i : ι) := ((a i).Y_mem hN (ready_input a r i)).integrable (by norm_num)
  unfold Y
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  exact sum_congr rfl fun i _ => by
    rw [integral_const_mul,(a i).Y_mean hN]

theorem X_components (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    centered P (X a c N α β) (White.fluctScale α β) =ᵐ[P]
      fun ω => ∑ j, signs c j * (data a j).Xscaled N α β ω := by
  filter_upwards [ae_all_iff.mpr fun i => (a i).X_split hN ha ha' hβ] with ω hω
  rw [centered,X_mean a c hN ha ha' hβ,X,expected,← Finset.sum_sub_distrib,
    Finset.sum_div,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,hω i,Pi.sub_apply,(a i).expected_split]
  simp only [signs,data,Datum.Xscaled,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem Y_components (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) (ω : Ω) :
    centered P (Y a c hN r) (√(κ*(2-α))) ω =
      ∑ j, signs c j * (data a j).Yscaled hN (r.sample (data a j)) ω := by
  rw [centered,Y_mean a c hN r,Y,expected,← Finset.sum_sub_distrib,
    Finset.sum_div,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  unfold Input.Y
  rw [Fintype.sum_bool,Pi.sub_apply,(a i).expected_split]
  simp only [signs,data,Datum.Yscaled,ite_true,Bool.false_eq_true,ite_false]
  ring

end Observations
end NonlinearEW.Positive
