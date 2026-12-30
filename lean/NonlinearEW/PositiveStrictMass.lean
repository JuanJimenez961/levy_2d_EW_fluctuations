import NonlinearEW.PositiveStrictRows

/-!
# Exact strict mass before imposing time boundaries
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

def strictShape (n : ℕ) (τ M b : ℝ) (δ v : Row) : ℝ≥0∞ :=
  {v | StrictAt n τ M b δ v}.indicator (fun v => reciprocal n δ * physical (n+1) v) v

def strictDensity (n : ℕ) (α κ M b : ℝ) (δ : Row) :=
  heatUnit ^ n * ∫⁻ v, strictShape n (2-α) M b δ v
    ∂rowLaw (sizes α (κ*(2-α)^2) M) (n+1)

def strictMass (n : ℕ) (κ M τ b : ℝ) :=
  4*π*τ * (d (n+1) * zParam κ M τ ^ (n+1) * exp (-(2*b)) ^ (n+1))

@[fun_prop] theorem strictShape_meas {A : Type} [MeasurableSpace A] (n : ℕ) (τ M b : ℝ)
    {δ v : A → Row} (hδ : Measurable δ) (hv : Measurable v) :
    Measurable (fun a => strictShape n τ M b (δ a) (v a)) := by
  have he : (fun a => strictShape n τ M b (δ a) (v a)) =
      {a | StrictAt n τ M b (δ a) (v a)}.indicator
        (fun a => reciprocal n (δ a) * physical (n+1) (v a)) := by
    funext a
    by_cases ha : StrictAt n τ M b (δ a) (v a) <;> simp [strictShape,ha]
  rw [he]
  exact Measurable.indicator (by fun_prop) (measurableSet_strictAt _ _ _ _ hδ hv)

@[fun_prop] theorem strictDensity_meas (n : ℕ) (α κ M b : ℝ) :
    Measurable (strictDensity n α κ M b) := by unfold strictDensity; fun_prop

theorem strictDensity_support (h : strictDensity n α κ M b δ ≠ 0) :
    ∀ i < n, δ i ∈ Set.Ioc 0 (fromLog (2-α) 1 b) := by
  intro i hi
  by_contra hδ
  have hf (v : Row) : strictShape n (2-α) M b δ v = 0 :=
    indicator_of_notMem (show ¬StrictAt n _ M b δ v from fun hv => hδ (hv.gaps i hi)) _
  exact h (by simp [strictDensity,hf])

theorem strictMass_nonneg (n : ℕ) (hk : 0 ≤ κ) (hM : 0 < M) (hτ : 0 ≤ τ) (b : ℝ) :
    0 ≤ strictMass n κ M τ b := by
  have := d_nonneg (n+1)
  unfold strictMass zParam
  positivity

theorem strictShape_eq (n : ℕ) (τ M b : ℝ) (δ v : Row) :
    strictShape n τ M b δ v =
      (∏ i ∈ range (n+1), strictSize τ M b (v i)) *
        ((∏ i ∈ range n, strictGap τ b (δ i)) *
          freeIndicator n (offsets τ 1 b δ) (offsets τ M (2*b) v)) := by
  by_cases hx : ∀ i < n, δ i ∈ Set.Ioc 0 (fromLog τ 1 b)
  · have he : (∏ i ∈ range n, strictGap τ b (δ i)) = reciprocal n δ :=
      prod_congr rfl fun i hi => indicator_of_mem (hx i (mem_range.mp hi)) _
    rw [he]
    by_cases hy : ∀ i < n+1, 2*b ≤ vertical τ M (v i)
    · have hf : (∏ i ∈ range (n+1), strictSize τ M b (v i)) = physical (n+1) v :=
        prod_congr rfl fun i hi => indicator_of_mem (hy i (mem_range.mp hi)) _
      have ha : StrictAt n τ M b δ v ↔ 0 ≤ best n (marginPath τ M b δ v) :=
        ⟨fun h => h.valid,fun h => ⟨hx,hy,h⟩⟩
      have hg : freeIndicator n (offsets τ 1 b δ) (offsets τ M (2*b) v) =
          hit 0 (best n (marginPath τ M b δ v)) := rfl
      rw [hf,hg]
      by_cases h : 0 ≤ best n (marginPath τ M b δ v) <;>
        simp [strictShape,indicator,hit,ha,h,mul_comm]
    · have h : ¬StrictAt n τ M b δ v := fun h => hy h.sizes
      push Not at hy
      obtain ⟨i,hi,hi'⟩ := hy
      rw [prod_eq_zero (mem_range.mpr hi) (show strictSize τ M b (v i) = 0 from
        indicator_of_notMem (show ¬ 2*b ≤ vertical τ M (v i) from not_le.mpr hi') _)]
      simp [strictShape,h]
  · have h : ¬StrictAt n τ M b δ v := fun h => hx h.gaps
    push Not at hx
    obtain ⟨i,hi,hi'⟩ := hx
    rw [prod_eq_zero (mem_range.mpr hi) (show strictGap τ b (δ i) = 0 from
      indicator_of_notMem hi' _)]
    simp [strictShape,h]

theorem free_reads_gap (n : ℕ) (y : Row) : Reads n (fun x => freeIndicator n x y) := by
  intro p q h
  unfold freeIndicator
  apply startIndicator_congr
  exact fun i hi => Prod.ext (h i hi) rfl

theorem free_reads_size (n : ℕ) (x : Row) : Reads (n+1) (freeIndicator n x) := by
  intro p q h
  unfold freeIndicator
  rw [h 0 (Nat.succ_pos _)]
  apply startIndicator_congr
  exact fun i hi => Prod.ext rfl (h _ (Nat.succ_lt_succ hi))

theorem freeIndicator_zero (n : ℕ) :
    (∫⁻ y, ∫⁻ x, freeIndicator n x y ∂rowLaw (volume.restrict (Set.Ici 0)) n
      ∂rowLaw marks (n+1)) = ENNReal.ofReal (d (n+1)) := by
  have h : heightLaw 0 = volume.restrict (Set.Ici 0) := by simp [heightLaw]
  rw [← h,freeIndicator_integral,augmentedFree_rec,zero_mul,add_zero,d_succ,
    ENNReal.ofReal_toReal]
  rw [← freeSet_measure]
  exact (freeSet_finite _).ne


theorem strictShape_integral (n : ℕ) (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (hb : 0 ≤ b) :
    (∫⁻ δ, ∫⁻ v, strictShape n (2-α) M b δ v
        ∂rowLaw (sizes α (κ*(2-α)^2) M) (n+1) ∂rowLaw volume n) =
      (ENNReal.ofReal (κ*(2-α)*M^(2-α)) * ENNReal.ofReal (exp (-(2*b))))^(n+1) *
        (ENNReal.ofReal (2-α)⁻¹ ^ n * ENNReal.ofReal (d (n+1))) := by
  let F (y : Row) := ∫⁻ x, freeIndicator n x y ∂rowLaw (volume.restrict (Set.Ici 0)) n
  have hF : Measurable F := by unfold F; fun_prop
  have hr : Reads (n+1) F := fun p q h => lintegral_congr fun x => free_reads_size n x p q h
  have hm : Measurable (uncurry (strictShape n (2-α) M b)) := by unfold uncurry; fun_prop
  let G := fun v : Row => ∏ i ∈ range (n+1), strictSize (2-α) M b (v i)
  have hg : Measurable G :=
    Finset.measurable_fun_prod _ fun i _ => (strictSize_meas _ _ _).comp (measurable_pi_apply i)
  have h1 (v : Row) :
      (∫⁻ δ, strictShape n (2-α) M b δ v ∂rowLaw volume n) =
        ENNReal.ofReal (2-α)⁻¹ ^ n * (G v * F (offsets (2-α) M (2*b) v)) := by
    have h' : Measurable (fun δ : Row => ∏ i ∈ range n, strictGap (2-α) b (δ i)) :=
      Finset.measurable_fun_prod _ fun i _ => (strictGap_meas _ _).comp (measurable_pi_apply i)
    simp_rw [strictShape_eq]
    rw [lintegral_const_mul _ (by exact h'.mul (by fun_prop)),
      strictGaps_row (sub_pos.mpr ha) b n (F := fun x => freeIndicator n x (offsets _ _ _ v))
        (by fun_prop) (free_reads_gap _ _),mul_left_comm]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop),strictSizes_row ha hk hM hb (n+1) hF hr]
  unfold F
  rw [freeIndicator_zero,mul_left_comm]

theorem strictDensity_total (n : ℕ) (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (hb : 0 ≤ b) :
    (∫⁻ δ, strictDensity n α κ M b δ ∂rowLaw volume n) =
      ENNReal.ofReal (strictMass n κ M (2-α) b) := by
  have hτ := sub_pos.mpr ha
  have hz : 0 ≤ zParam κ M (2-α) := by unfold zParam; positivity
  have hd := d_nonneg (n+1)
  unfold strictDensity
  rw [lintegral_const_mul _ (by fun_prop),strictShape_integral n ha hk hM hb,
    strictMass,ENNReal.ofReal_mul (show 0 ≤ 4*π*(2-α) by positivity),
    ENNReal.ofReal_mul (show 0 ≤ d (n+1)*zParam κ M (2-α) ^ (n+1) by positivity),
    ENNReal.ofReal_mul hd,ENNReal.ofReal_pow hz,ENNReal.ofReal_pow (exp_pos _).le,mul_pow,
    pow_succ (ENNReal.ofReal (κ * _ * _)),pow_succ (ENNReal.ofReal (zParam _ _ _))]
  have he := congrArg (· ^ n) (physical_constant hτ hk hM)
  rw [mul_pow,mul_pow] at he
  rw [← he,free_constant hτ]
  ring

end NonlinearEW.Positive
