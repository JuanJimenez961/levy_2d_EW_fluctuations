import NonlinearEW.OrderedGaussian

/-!
# Spatial integration of restarted products

At fixed ordered times, pairing the unrestarted heat product with a
restarted one has at least the squared spatial mass of the latter. This
estimate is uniform in the number and positions of the restarts.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive (Row clockRow placeRow sizeRow traceRow descending visitWeight
  strictKernel strictKernel_meas strictKernel_eq strict_support retained
  innerHeat innerProduct innerProduct_finite measurable_heat_at sliceSquare Strict StrictAt
  innerGap vertical)
variable {u v : Row} {r s H : ℝ}
open NonlinearEW.Positive (Bits picked incoming cost pinned height marginPath coords
  lengths lengths_inner checkPath marks rowLaw row_ae marks_ae atomChi)
variable {E : Row} {S : Bits}
open NonlinearEW.Positive (paste nonePicked row_step heatUnit planar_symm planar_heat
  heat_square halfHeat measurable_traceRow measurable_row_rest)
variable {w : ℕ → Plane} {σ d e : ℝ}

def restartMass (t : ℝ) : Bits → ℕ → ℝ → Row → ℝ≥0∞
  | _,0,_,_ => 1
  | S,n+1,r,u =>
    edgeMass (if S 0 then t-u 0 else r-u 0) *
      restartMass t (rest S) n (u 0) (rest u)

lemma restart_edge (t : ℝ) (x : Plane) (S : Bits) (n : ℕ) (r : ℝ) (y : Plane)
    (u : Row) (z : Plane) (w : ℕ → Plane) :
    restart t x S (n+1) (r,y) u (push z w) =
      restart t x (rest S) n (u 0,z) (rest u) w *
        heat (if S 0 then t-u 0 else r-u 0) (if S 0 then x else y) z := by
  cases hs : S 0 <;> simp [restart,hs]

theorem restart_square (ht : r ≤ t) (hu : descending n r u) (x y : Plane) (S : Bits) :
    (∫⁻ w, restart t x S n (r,y) u w ^ 2 ∂rowLaw volume n) =
      restartMass t S n r u := by
  induction n generalizing r y S u with
  | zero => simp [restart,restartMass,rowLaw]
  | succ n ih =>
    have hδ : 0 < (if S 0 then t-u 0 else r-u 0) := by
      split <;> exact sub_pos.mpr (by linarith [hu.1.2])
    rw [row_step _ (by fun_prop),restartMass]
    have he (z : Plane) :
        (∫⁻ w, restart t x S (n+1) (r,y) u (push z w) ^ 2 ∂rowLaw volume n) =
          restartMass t (rest S) n (u 0) (rest u) *
            (heat (if S 0 then t-u 0 else r-u 0) (if S 0 then x else y) z)^2 := by
      simp_rw [restart_edge,mul_pow]
      rw [lintegral_mul_const _ (by fun_prop),ih (hu.1.2.le.trans ht) hu.2]
    simp_rw [he]
    rw [lintegral_const_mul _ (by fun_prop),edgeMass_square hδ,mul_comm]

def gaussianPair (t : ℝ) (x : Plane) (S : Bits) (n : ℕ)
    (r : ℝ) (u : Row) (y : Plane) :=
  ∫⁻ w, traceRow heat (fun _ => 1) n (r,y) u w * restart t x S n (r,y) u w
    ∂rowLaw volume n

@[fun_prop] lemma measurable_gaussianPair (t : ℝ) (x : Plane) (S : Bits) (n : ℕ)
    (r : ℝ) (u : Row) : Measurable (gaussianPair t x S n r u) := by
  let f := fun a : Plane × (ℕ → Plane) => traceRow heat (fun _ => 1) n (r,a.1) u a.2
  let g := fun a : Plane × (ℕ → Plane) => restart t x S n (r,a.1) u a.2
  have hf : Measurable f := measurable_traceRow measurable_heat measurable_const _
    (measurable_const.prodMk measurable_fst) measurable_const measurable_snd
  have hg : Measurable g := by unfold g; fun_prop
  exact (hf.mul hg).lintegral_prod_right'

theorem gaussianPair_step (t : ℝ) (x : Plane) (S : Bits) (n : ℕ)
    (r : ℝ) (u : Row) (y : Plane) :
    gaussianPair t x S (n+1) r u y =
      ∫⁻ z, pairEdge x (r-u 0) (t-u 0) (S 0) y z *
        gaussianPair t x (rest S) n (u 0) (rest u) z := by
  have hm : Measurable (traceRow heat (fun _ => 1) (n+1) (r,y) u) :=
    Positive.traceRow_measurable measurable_const _ _ _
  rw [gaussianPair,row_step _ (by apply Measurable.mul hm; fun_prop)]
  apply lintegral_congr
  intro z
  have hg : Measurable (traceRow heat (fun _ => 1) n (u 0,z) (rest u)) :=
    Positive.traceRow_measurable measurable_const _ _ _
  rw [gaussianPair,← lintegral_const_mul _ (by apply Measurable.mul hg; fun_prop)]
  apply lintegral_congr
  intro w
  rw [restart_edge,traceRow,Positive.push_zero,Positive.rest_push,pairEdge]
  dsimp only
  ring

theorem gaussianPair_lower (hu : descending n r u) (hσ : σ ∈ Ioc 0 (t-r))
    (x : Plane) (S : Bits) :
    restartMass t S n r u ≤
      ∫⁻ y, heat σ x y * gaussianPair t x S n r u y := by
  induction n generalizing u r S σ with
  | zero => simp [restartMass,gaussianPair,traceRow,restart,rowLaw,
      heat_lintegral_eq_one hσ.1]
  | succ n ih =>
    simp_rw [gaussianPair_step,restartMass]
    exact edge_step (sub_pos.mpr hu.1.2) hσ.1 (by linarith [hσ.2])
      x _ (measurable_gaussianPair ..) (fun _ hd => ih hu.2 hd _)

theorem gaussian_comparison (hu : descending n t u) (x : Plane) (S : Bits) :
    (∫⁻ w, restart t x S n (t,x) u w ^ 2 ∂rowLaw volume n) ≤
      ∫⁻ w, traceRow heat (fun _ => 1) n (t,x) u w * restart t x S n (t,x) u w
        ∂rowLaw volume n := by
  rw [restart_square le_rfl hu]
  change _ ≤ gaussianPair _ _ _ _ _ _ _
  cases n with
  | zero => simp [restartMass,gaussianPair,traceRow,restart,rowLaw]
  | succ n =>
    have hδ := sub_pos.mpr hu.1.2
    have hi := gaussianPair_lower hu.2
      (show (t-u 0)/2 ∈ Ioc 0 (t-u 0) from ⟨half_pos hδ,half_le_self hδ.le⟩) x (rest S)
    rw [gaussianPair_step,restartMass]
    simp only [pairEdge,ite_self,← sq,heat_square hδ,halfHeat,
      show heatUnit * ENNReal.ofReal (t-u 0)⁻¹ = edgeMass (t-u 0) from rfl]
    simp_rw [mul_assoc (edgeMass _)]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact mul_le_mul' le_rfl hi

end NonlinearEW.Ordered
