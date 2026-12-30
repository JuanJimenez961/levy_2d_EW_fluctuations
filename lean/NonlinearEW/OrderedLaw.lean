import NonlinearEW.PositiveCost
import StablePAM.Solution.Cutoff

/-!
# Product intensity on strictly ordered jumps

Paths list jumps from latest to earliest. The law on the first n
coordinates is the n-fold product of the intensity, with the unused tail
fixed at zero. Restriction to decreasing times gives the ordered simplex.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

abbrev Path (X : Type) := ℕ → Atom X

omit [Zero X] in
@[fun_prop] theorem measurable_push {A : Type*} [MeasurableSpace A] {z : A → Atom X}
    {p : A → Path X} (hz : Measurable z) (hp : Measurable p) :
    Measurable fun a => push (z a) (p a) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | zero => exact hz
  | succ i => exact (measurable_pi_apply i).comp hp

omit [Zero X] in
@[fun_prop] theorem measurable_rest : Measurable (rest (α := Atom X)) :=
  Measurable.of_eval fun i => measurable_pi_apply (i+1)

def unshift : Atom X × Path X ≃ᵐ Path X where
  toFun a := push a.1 a.2
  invFun p := (p 0, rest p)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl
  measurable_toFun := measurable_push measurable_fst measurable_snd
  measurable_invFun := (measurable_pi_apply 0).prodMk measurable_rest

def raw (μ : Measure (Atom X)) : ℕ → Measure (Path X)
  | 0 => Measure.dirac 0
  | n+1 => (μ.prod (raw μ n)).map (fun a => push a.1 a.2)

instance raw_sfinite [SFinite μ] (n : ℕ) : SFinite (raw μ n) := by
  induction n with
  | zero => rw [raw]; infer_instance
  | succ n ih => rw [raw]; infer_instance

instance raw_sigmaFinite [SigmaFinite μ] (n : ℕ) : SigmaFinite (raw μ n) := by
  induction n with
  | zero => rw [raw]; infer_instance
  | succ n ih =>
    rw [raw]
    exact unshift.sigmaFinite_map

def before : ℕ → ℝ → Path X → Prop
  | 0, _, _ => True
  | n+1, t, p => (p 0).1 < t ∧ before n (p 0).1 (rest p)

omit [Zero X] in
theorem measurableSet_before {A : Type*} [MeasurableSpace A] (n : ℕ) {t : A → ℝ}
    {p : A → Path X} (ht : Measurable t) (hp : Measurable p) :
    MeasurableSet {a | before n (t a) (p a)} := by
  induction n generalizing t p with
  | zero => simp [before]
  | succ n ih =>
    have h := ((measurable_pi_apply 0).comp hp).fst
    exact (measurableSet_lt h ht).inter (ih h (measurable_rest.comp hp))

omit [Zero X] in
theorem measurable_before (n : ℕ) (t : ℝ) : MeasurableSet {p : Path X | before n t p} :=
  measurableSet_before n measurable_const measurable_id

def simplex (μ : Measure (Atom X)) (n : ℕ) (t : ℝ) : Measure (Path X) :=
  (raw μ n).restrict {p | before n t p}

instance simplex_sfinite [SFinite μ] (n : ℕ) (t : ℝ) : SFinite (simplex μ n t) := by
  unfold simplex
  infer_instance

instance simplex_sigmaFinite [SigmaFinite μ] (n : ℕ) (t : ℝ) : SigmaFinite (simplex μ n t) := by
  unfold simplex
  infer_instance

theorem simplex_ae (n : ℕ) (t : ℝ) : ∀ᵐ p ∂simplex μ n t, before n t p :=
  ae_restrict_mem (measurable_before _ _)

@[simp] theorem simplex_zero (μ : Measure (Atom X)) (t : ℝ) :
    simplex μ 0 t = Measure.dirac 0 := by
  simp [simplex, raw, before]

theorem raw_step [SFinite μ] {F : Path X → ℝ≥0∞} (n : ℕ) (hF : Measurable F) :
    (∫⁻ p, F p ∂raw μ (n+1)) = ∫⁻ z, ∫⁻ p, F (push z p) ∂raw μ n ∂μ := by
  have hm := measurable_push (X:=X) (A:=Atom X × Path X) measurable_fst measurable_snd
  rw [raw, lintegral_map hF hm]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

theorem simplex_step [SFinite μ] {F : Path X → ℝ≥0∞} (n : ℕ) (t : ℝ) (hF : Measurable F) :
    (∫⁻ p, F p ∂simplex μ (n+1) t) =
      ∫⁻ z in {z | z.1 < t}, ∫⁻ p, F (push z p) ∂simplex μ n z.1 ∂μ := by
  have hm : MeasurableSet {z : Atom X | z.1 < t} := measurableSet_lt measurable_fst measurable_const
  rw [simplex, ← lintegral_indicator (measurable_before _ _),
    raw_step _ (hF.indicator (measurable_before _ _)), ← lintegral_indicator hm]
  apply lintegral_congr
  intro z
  by_cases hz : z.1 < t
  · rw [indicator_of_mem hz, simplex, ← lintegral_indicator (measurable_before _ _)]
    apply lintegral_congr
    intro p
    by_cases hp : before n z.1 p
    · rw [indicator_of_mem (show before (n+1) t (push z p) from ⟨hz,hp⟩),indicator_of_mem hp]
    · rw [indicator_of_notMem (show ¬before (n+1) t (push z p) from fun h => hp h.2),
        indicator_of_notMem hp]
  · rw [indicator_of_notMem hz]
    simp [indicator, before, hz]

theorem measurable_simplex_lintegral [SFinite μ] {A : Type*} [MeasurableSpace A]
    (n : ℕ) {t : A → ℝ} (ht : Measurable t) {F : A × Path X → ℝ≥0∞}
    (hF : Measurable F) : Measurable (fun a => ∫⁻ p, F (a,p) ∂simplex μ n (t a)) := by
  have hm := hF.indicator (measurableSet_before n (ht.comp measurable_fst) measurable_snd)
  simp_rw [simplex, ← lintegral_indicator (measurable_before _ _)]
  exact hm.lintegral_prod_right'

end NonlinearEW.Ordered
