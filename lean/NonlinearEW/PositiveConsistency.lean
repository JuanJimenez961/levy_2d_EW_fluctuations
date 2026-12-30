import NonlinearEW.PositiveExponentialMerge

/-! # Consistency of the averaged cutoff on every subset -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem compress_lintegral {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    {n : ℕ} {u : Row} (hu : descending n t u) (M : ℝ) (v : Row) (s : Bits)
    {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ E, F (compress n (coords n τ M (lengths n t u) v E) s) ∂rowLaw marks (n+1)) =
      ∫⁻ E, F (coords (selected n s).card τ M
        (lengths (selected n s).card t (subrow n u s)) (subrow n v s) E)
          ∂rowLaw marks ((selected n s).card+1) := by
  induction n generalizing t u v s F with
  | zero =>
    simp [selected,compress,lengths,subrow]
    refine lintegral_congr fun E => congrArg F ?_
    funext i
    simp [coords]
  | succ n ih =>
    have hd := lengths_pos ht hu
    rw [card_selected_succ, subrow,subrow]
    split
    next hs =>
      have ht' := hu.1.1
      have hm (k : ℕ) (a : Bits) (b : ℝ) (w r : Row) : Measurable
          (fun E => compress k (coords k τ M (lengths k b w) r E) a) :=
        (measurable_compress _ _).comp (by fun_prop)
      conv_lhs => rw [row_step _ (by exact hF.comp (hm _ _ _ _ _))]
      conv_rhs => rw [row_step _ (by fun_prop)]
      refine lintegral_congr fun e => ?_
      simp only [compress,ite_eq_left hs,coords_step,lengths,push_zero,rest_push]
      exact ih ht' hu.2 (rest v) (rest s)
        (F := fun p => F (push (height τ (t-u 0) e,vertical τ M (v 0)) p)) (by fun_prop)
    next hs =>
      have h₀ := hd 0 (by omega)
      have h₁ := hd 1 (by omega)
      have hm : Measurable (fun E => F (compress n
          (coords n τ M (lengths n t (rest u)) (rest v) E) (rest s))) :=
        hF.comp ((measurable_compress _ _).comp (by fun_prop))
      rw [Nat.add_zero]
      apply Eq.trans _ (ih ht (descending_mono hu.2 hu.1.2.le) (rest v) (rest s) hF)
      apply Eq.trans _ (mergeRow_lintegral h₀ h₁ n hm)
      refine lintegral_congr_ae ?_
      filter_upwards [row_ae _ marks_ae] with E he
      rw [compress,ite_eq_right hs,coords_merge hτ h₀ h₁ (he 0 (by omega)) (he 1 (by omega)),
        addFirst_lengths]

theorem flag_lintegral {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    {n : ℕ} {u : Row} (hu : descending n t u) (M : ℝ) (v : Row)
    {J : Finset ℕ} (hJ : J ⊆ range n) (e : Ends) :
    (∫⁻ E, ENNReal.ofReal (flag (score e n (coords n τ M (lengths n t u) v E)) J)
        ∂rowLaw marks (n+1)) =
      ∫⁻ E, ENNReal.ofReal (checkPath e J.card τ M t (subrow n u (bits J))
        (subrow n v (bits J)) E) ∂rowLaw marks (J.card+1) := by
  have hF : Measurable (fun p => ENNReal.ofReal (flag (score e J.card p) (range J.card))) :=
    (measurable_flag _ fun j => (continuous_score e J.card j).measurable).ennreal_ofReal
  have h := compress_lintegral hτ ht hu M v (bits J) hF
  rw [selected_bits hJ] at h
  apply Eq.trans _ h
  refine lintegral_congr fun E => ?_
  have he := flag_compress n (bits J) (coords n τ M (lengths n t u) v E) e
  rw [selected_bits hJ] at he
  rw [he]


/-- Probability of admissibility, with the upper size cutoff imposed
separately by restricting the size law. -/
def chi (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) : ℝ :=
  ∫ E, checkPath e n τ M t u v E ∂rowLaw marks (n+1)

@[fun_prop] theorem measurable_chi {X : Type} [MeasurableSpace X] (e : Ends) (n : ℕ)
    {τ M t : X → ℝ} {u v : X → Row}
    (hτ : Measurable τ) (hM : Measurable M) (ht : Measurable t)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => chi e n (τ x) (M x) (t x) (u x) (v x) := by
  have h := measurable_checkPath e n (hτ.comp (measurable_fst (β := Row))) (hM.comp measurable_fst)
    (ht.comp measurable_fst) (hu.comp measurable_fst) (hv.comp measurable_fst) measurable_snd
  exact (h.stronglyMeasurable.integral_prod_right' (ν := rowLaw marks (n+1))).measurable

theorem flag_mem (s : Finset ℕ → ℝ) (U : Finset ℕ) : flag s U ∈ Set.Icc (0:ℝ) 1 := by
  unfold flag
  split <;> simp

theorem integrable_flag (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) (J : Finset ℕ) :
    Integrable (fun E => flag (score e n (coords n τ M (lengths n t u) v E)) J)
      (rowLaw marks (n+1)) := by
  refine (integrable_const (1:ℝ)).mono'
    (measurable_flag _ (fun I => measurable_score e n I (by fun_prop))).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro E
  rw [Real.norm_eq_abs,abs_of_nonneg (flag_mem _ _).1]
  exact (flag_mem _ _).2

theorem integrable_checkPath (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) :
    Integrable (checkPath e n τ M t u v) (rowLaw marks (n+1)) :=
  integrable_flag e n τ M t u v _

theorem integrable_signedCheck (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) :
    Integrable (signedCheck e n τ M t u v) (rowLaw marks (n+1)) := by
  unfold signedCheck defect delta
  exact integrable_finsetSum _ (fun J _ => (integrable_flag e n τ M t u v J).const_mul _)

theorem chi_nonneg (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) : 0 ≤ chi e n τ M t u v :=
  integral_nonneg (fun _ => (flag_mem _ _).1)

theorem chi_le_one (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) : chi e n τ M t u v ≤ 1 := by
  apply (integral_mono (integrable_checkPath e n τ M t u v) (integrable_const (1:ℝ))
    (fun _ => (flag_mem _ _).2)).trans
  simp

theorem abs_chi (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) : |chi e n τ M t u v| ≤ 1 := by
  rw [abs_of_nonneg (chi_nonneg _ _ _ _ _ _ _)]
  exact chi_le_one _ _ _ _ _ _ _

@[simp] theorem chi_zero (e : Ends) (τ M t : ℝ) (u v : Row) : chi e 0 τ M t u v = 1 := by
  have he (p : Path) : valid (score e 0 p) (range 0) := by
    intro J hJ
    have h : J = ∅ := by simpa using hJ
    rw [h,score_empty]
  simp only [chi,checkPath,flag_one (he _)]
  simp

theorem ofReal_chi (e : Ends) (n : ℕ) (τ M t : ℝ) (u v : Row) :
    ENNReal.ofReal (chi e n τ M t u v) =
      ∫⁻ E, ENNReal.ofReal (checkPath e n τ M t u v E) ∂rowLaw marks (n+1) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_checkPath _ _ _ _ _ _ _)
    (Eventually.of_forall fun _ => (flag_mem _ _).1)

theorem flag_integral {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    {n : ℕ} {u : Row} (hu : descending n t u) (M : ℝ) (v : Row)
    {J : Finset ℕ} (hJ : J ⊆ range n) (e : Ends) :
    (∫ E, flag (score e n (coords n τ M (lengths n t u) v E)) J ∂rowLaw marks (n+1)) =
      chi e J.card τ M t (subrow n u (bits J)) (subrow n v (bits J)) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => (flag_mem _ _).1))
    (chi_nonneg _ _ _ _ _ _ _)).mp
  rw [ofReal_chi,ofReal_integral_eq_lintegral_ofReal (integrable_flag _ _ _ _ _ _ _ _)
    (Eventually.of_forall fun _ => (flag_mem _ _).1)]
  exact flag_lintegral hτ ht hu M v hJ e

/-- The Möbius coefficient of the averaged rule equals the mean
of the signed coefficient for a common realization of the heights. -/
theorem signed_integral {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    {n : ℕ} {u : Row} (hu : descending n t u) (M : ℝ) (v : Row) (e : Ends) :
    (∫ E, signedCheck e n τ M t u v E ∂rowLaw marks (n+1)) =
      delta (fun J => chi e J.card τ M t (subrow n u (bits J)) (subrow n v (bits J)))
        (range n) := by
  unfold signedCheck defect delta
  rw [integral_finsetSum _ (by intro J _; exact (integrable_flag e n τ M t u v J).const_mul _)]
  exact sum_congr rfl fun J hJ => by
    rw [integral_const_mul,flag_integral hτ ht hu M v (mem_powerset.mp hJ)]

end NonlinearEW.Positive
