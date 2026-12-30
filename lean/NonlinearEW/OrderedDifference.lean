import NonlinearEW.OrderedIntegral
import NonlinearEW.PositiveMobius

/-!
# Finite differences on the Poisson configuration space

The subset difference uses the very same Möbius transform as the
admissibility defect. Insertion of the complementary atoms gives the
finite identity underlying the comparison of restricted chaoses.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X]
open NonlinearEW.Positive (delta delta_insert delta_duality)

def additions (p : Path X) (J : Finset ℕ) : Env X := ∑ j ∈ J, Measure.dirac (p j)

def diff (z : Atom X) (H : Env X → ℝ) (m : Env X) := H (m + Measure.dirac z) - H m

def D (H : Env X → ℝ) (J : Finset ℕ) (p : Path X) (m : Env X) :=
  delta (fun U => H (m + additions p U)) J

variable {H : Env X → ℝ} {J : Finset ℕ} {i : ℕ} {B : ℝ}

lemma measurable_diff (hH : Measurable H) (z : Atom X) : Measurable (diff z H) :=
  (hH.comp (measurable_id.add measurable_const)).sub hH

lemma diff_bound (hH : ∀ m, |H m| ≤ B) (z : Atom X) (m : Env X) : |diff z H m| ≤ 2*B :=
  (abs_sub _ _).trans ((add_le_add (hH _) (hH _)).trans_eq (two_mul B).symm)

@[simp] lemma additions_empty (p : Path X) : additions p ∅ = 0 := by simp [additions]

lemma additions_insert (hi : i ∉ J) (p : Path X) :
    additions p (insert i J) = Measure.dirac (p i) + additions p J :=
  Finset.sum_insert hi

lemma measurable_additions (J : Finset ℕ) : Measurable (fun p : Path X => additions p J) := by
  unfold additions
  exact Finset.measurable_sum _ (fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i))

lemma measurable_D (hH : Measurable H) (J : Finset ℕ) : Measurable (uncurry (D H J)) := by
  change Measurable fun u : Path X × Env X =>
    ∑ U ∈ J.powerset, (-1:ℝ) ^ (J.card - U.card) * H (u.2 + additions u.1 U)
  exact Finset.measurable_sum _ fun U _ => measurable_const.mul
    (hH.comp (measurable_snd.add ((measurable_additions U).comp measurable_fst)))

@[simp] lemma D_empty (H : Env X → ℝ) (p : Path X) (m : Env X) :
    D H ∅ p m = H m := by simp [D]

lemma D_sub (H G : Env X → ℝ) (J : Finset ℕ) (p : Path X) (m : Env X) :
    D (fun n => H n - G n) J p m = D H J p m - D G J p m := by
  simp only [D,delta,mul_sub,Finset.sum_sub_distrib]

lemma D_insert (H : Env X → ℝ) (hi : i ∉ J) (p : Path X) (m : Env X) :
    D H (insert i J) p m = D H J p (m + Measure.dirac (p i)) - D H J p m := by
  unfold D
  rw [delta_insert _ hi]
  congr 1
  refine Finset.sum_congr rfl fun U hu => ?_
  have h : i ∉ U := fun e => hi (Finset.mem_powerset.mp hu e)
  simp only [additions_insert h,add_assoc]

lemma D_bound (hH : ∀ m, |H m| ≤ B) (J : Finset ℕ) (p : Path X) (m : Env X) :
    |D H J p m| ≤ 2^J.card * B := by
  induction J using Finset.induction_on generalizing m with
  | empty => simpa using hH m
  | @insert i J hi ih =>
    rw [D_insert _ hi,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc,two_mul]
    exact (abs_sub _ _).trans (add_le_add (ih _) (ih _))

private lemma delta_shift (f : Finset ℕ → ℝ) (J : Finset ℕ) :
    delta f (J.image Nat.succ) = delta (fun U => f (U.image Nat.succ)) J := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i J hi ih =>
    have h : i.succ ∉ J.image Nat.succ := by simpa using hi
    rw [Finset.image_insert,delta_insert _ h,delta_insert _ hi,ih,ih]
    simp only [Finset.image_insert]

private lemma range_shift (k : ℕ) :
    Finset.range (k+1) = insert 0 ((Finset.range k).image Nat.succ) := by
  ext j
  cases j <;> simp

lemma D_succ (H : Env X → ℝ) (k : ℕ) (z : Atom X) (p : Path X) (m : Env X) :
    D H (Finset.range (k+1)) (push z p) m =
      D (diff z H) (Finset.range k) p m := by
  have h : 0 ∉ (Finset.range k).image Nat.succ := by simp
  have he (U : Finset ℕ) : additions (push z p) (U.image Nat.succ) = additions p U :=
    Finset.sum_image Nat.succ_injective.injOn
  rw [range_shift,D_insert _ h,NonlinearEW.Positive.push_zero,D,D,delta_shift,delta_shift]
  unfold D diff delta
  simp only [he,add_assoc,add_comm (Measure.dirac z),mul_sub,Finset.sum_sub_distrib]

lemma D_complement (H : Env X → ℝ) {U V : Finset ℕ} (h : Disjoint U V)
    (p : Path X) (m : Env X) :
    (∑ A ∈ V.powerset, D H (U ∪ A) p m) = D H U p (m + additions p V) := by
  induction V using Finset.induction_on generalizing m with
  | empty => simp
  | @insert i V hi ih =>
    obtain ⟨hiu,hv⟩ := Finset.disjoint_insert_right.mp h
    have he (A : Finset ℕ) (ha : A ∈ V.powerset) :
        D H (U ∪ insert i A) p m =
          D H (U ∪ A) p (m + Measure.dirac (p i)) - D H (U ∪ A) p m := by
      have hin : i ∉ U ∪ A := fun e => (Finset.mem_union.mp e).elim hiu
        (fun e' => hi (Finset.mem_powerset.mp ha e'))
      rw [Finset.union_insert,D_insert _ hin]
    rw [Finset.sum_powerset_insert hi,Finset.sum_congr rfl he,Finset.sum_sub_distrib,
      add_sub_cancel,ih hv,additions_insert hi,add_assoc]

/-- The finite duality identity, evaluated at a configuration. -/
theorem finite_duality (H : Env X → ℝ) (b : Finset ℕ → ℝ) (S : Finset ℕ)
    (p : Path X) (m : Env X) :
    (∑ A ∈ S.powerset, b A * D H A p m) =
      ∑ U ∈ S.powerset, delta b U * D H U p (m + additions p (S \ U)) := by
  rw [delta_duality b (fun A => D H A p m)]
  exact Finset.sum_congr rfl fun U _ =>
    congrArg (delta b U * ·) (D_complement H
      (Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi) p m)

lemma shifted_delta (f : Finset ℕ → ℝ) (J : Finset ℕ) :
    delta f (J.image Nat.succ) = delta (fun U => f (U.image Nat.succ)) J :=
  delta_shift f J

lemma split_range (k : ℕ) :
    Finset.range (k+1) = insert 0 ((Finset.range k).image Nat.succ) :=
  range_shift k

end NonlinearEW.Ordered
