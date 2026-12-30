import NonlinearEW.PositiveDilation
import NonlinearEW.OrderedWeight

/-!
# Ordered masks from auxiliary heights

The size band is supplied by the heat product. Within that band,
`atomChi` is exactly the auxiliary probability, and its ordered
Möbius coefficient is the average of the signed differences.
-/
open MeasureTheory StablePAM Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

variable {X : Type}

def clockRow (p : Ordered.Path X) : Row := fun i => (p i).1
def sizeRow (β : ℝ) (p : Ordered.Path X) : Row := fun i => β * (p i).2.2
def placeRow (p : Ordered.Path X) : ℕ → X := fun i => (p i).2.1

def atomChi (e : Ends) (τ M t β : ℝ) (n : ℕ) (p : Ordered.Path X) :=
  chi e n τ M t (clockRow p) (sizeRow β p)

section
variable [MeasurableSpace X]

@[fun_prop] theorem measurable_clockRow : Measurable (clockRow (X := X)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst

@[fun_prop] theorem measurable_sizeRow {A : Type} [MeasurableSpace A]
    {β : A → ℝ} {p : A → Ordered.Path X} (hβ : Measurable β) (hp : Measurable p) :
    Measurable fun x => sizeRow (β x) (p x) :=
  Measurable.of_eval fun i => hβ.mul ((measurable_pi_apply i).comp hp).snd.snd

@[fun_prop] theorem measurable_placeRow : Measurable (placeRow (X := X)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).snd.fst

@[fun_prop] theorem measurable_atomChi {A : Type} [MeasurableSpace A]
    (e : Ends) (n : ℕ) {τ M t β : A → ℝ} {p : A → Ordered.Path X}
    (hτ : Measurable τ) (hM : Measurable M) (ht : Measurable t) (hβ : Measurable β)
    (hp : Measurable p) :
    Measurable fun x => atomChi e (τ x) (M x) (t x) (β x) n (p x) := by
  unfold atomChi
  fun_prop

theorem atomChi_mask (e : Ends) (τ M t β : ℝ) :
    Ordered.Mask (atomChi (X := X) e τ M t β) where
  meas _ := measurable_atomChi _ _ measurable_const measurable_const measurable_const
    measurable_const measurable_id
  bound _ _ := abs_chi _ _ _ _ _ _ _

end

@[simp] theorem atomChi_zero (e : Ends) (τ M t β : ℝ) (p : Ordered.Path X) :
    atomChi e τ M t β 0 p = 1 := chi_zero _ _ _ _ _ _

variable [Zero X]

theorem clock_subrow (n : ℕ) (p : Ordered.Path X) (s : Bits) :
    clockRow (subrow n p s) = subrow n (clockRow p) s :=
  subrow_map (f := Prod.fst) rfl _ _ _

theorem size_subrow (β : ℝ) (n : ℕ) (p : Ordered.Path X) (s : Bits) :
    sizeRow β (subrow n p s) = subrow n (sizeRow β p) s :=
  subrow_map (f := fun z : Atom X => β * z.2.2) (mul_zero _) _ _ _

theorem mobius_eq {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    {n : ℕ} {p : Ordered.Path X} (hp : Ordered.between 0 n t p) (M β : ℝ) (e : Ends) :
    (∫ E, signedCheck e n τ M t (clockRow p) (sizeRow β p) E ∂rowLaw marks (n+1)) =
      Ordered.mobius (atomChi e τ M t β) n p := by
  have hu : descending n t (clockRow p) := Ordered.between_zero_iff.mp hp
  rw [signed_integral hτ ht hu,Ordered.mobius]
  simp only [atomChi,clock_subrow,size_subrow]
end NonlinearEW.Positive
