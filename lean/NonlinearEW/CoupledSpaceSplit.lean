import NonlinearEW.CoupledSpaceVectors

/-!
# Splitting finite sets of tests into input and output coordinates
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Coupled

open NonlinearEW.StrongSpace
open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
variable {q : ℝ}

/-- A mixed finite family can be read from two finite lists, even
if the original coordinate set belongs to a higher universe. -/
lemma split_family {I K J : Type*} [Fintype J] (c : J → I ⊕ K) :
    ∃ (m n : ℕ) (a : Fin m → I) (b : Fin n → K) (e : J ≃ Fin m ⊕ Fin n),
      ∀ j, Sum.map a b (e j) = c j := by
  classical
  let p (j : J) := (c j).isLeft = true
  have hp (j : {j // ¬ p j}) : (c j).isRight = true := by
    have h : (c j).isLeft ≠ true := j.2
    simpa using h
  let e := Fintype.equivFin {j // p j}
  let f := Fintype.equivFin {j // ¬ p j}
  let a (i) := (c (e.symm i)).getLeft (e.symm i).2
  let b (i) := (c (f.symm i)).getRight (hp _)
  let d := ((Equiv.sumCongr e.symm f.symm).trans (Equiv.sumCompl p))
  refine ⟨_,_,a,b,d.symm,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := d.surjective j
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl i => exact Sum.inl_getLeft _ _
  | inr i => exact Sum.inr_getRight _ _

lemma permute_vector {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (e : J → I ⊕ K) :
    Continuous fun x : EuclideanSpace ℝ (I ⊕ K) => Joint.vector (fun j y => y (e j)) x :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun j => PiLp.continuous_apply _ _ (e j))

lemma split_limit {I K : Type*} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : (n : ℕ) → Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → I ⊕ K → Ωn n → ℝ) (Y : I ⊕ K → Ω → ℝ)
    (h : ∀ {m k : ℕ} (a : Fin m → I) (b : Fin k → K), TendstoInDistribution
      (fun n => Joint.vector (X n ∘ Sum.map a b)) atTop
      (Joint.vector (Y ∘ Sum.map a b)) P probability)
    {J : Type*} [Fintype J] (c : J → I ⊕ K) :
    TendstoInDistribution (fun n => Joint.vector (X n ∘ c)) atTop
      (Joint.vector (Y ∘ c)) P probability := by
  obtain ⟨m,k,a,b,e,he⟩ := split_family c
  refine ((h a b).continuous_comp (permute_vector e)).congr ?_ ?_
  · intro n
    exact ae_of_all _ fun ω => by
      ext j
      change X n (Sum.map a b (e j)) ω = X n (c j) ω
      rw [he]
  · exact ae_of_all _ fun ω => by
      ext j
      change Y (Sum.map a b (e j)) ω = Y (c j) ω
      rw [he]

end NonlinearEW.Coupled
