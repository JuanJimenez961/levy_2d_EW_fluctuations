import NonlinearEW.PositiveMaskEnergy

/-! # Squaring a planar heat product -/
open MeasureTheory StablePAM Set Function Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def halfHeat (t : ℝ) (x y : Plane) := heat (t/2) x y

attribute [local irreducible] StablePAM.heat

theorem halfHeat_transition : IsTransitionDensity halfHeat volume where
  measurable := (StablePAM.measurable_heat (d := 2)).comp (show Measurable
    (fun q : ℝ × Plane × Plane => (q.1/2,q.2.1,q.2.2)) by fun_prop)
  lintegral_eq_one t x ht := heat_lintegral_eq_one (by positivity : 0 < t/2) x
  chapman_kolmogorov s t x y hs ht := by
    unfold halfHeat
    rw [heat_chapman_kolmogorov (by positivity) (by positivity),add_div]

@[fun_prop] theorem measurable_heat_at {A : Type} [MeasurableSpace A]
    {t : A → ℝ} {x y : A → Plane} (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => heat (t a) (x a) (y a) :=
  (StablePAM.measurable_heat (d := 2)).comp (ht.prodMk (hx.prodMk hy))

@[fun_prop] theorem measurable_halfHeat {A : Type} [MeasurableSpace A]
    {t : A → ℝ} {x y : A → Plane} (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => halfHeat (t a) (x a) (y a) :=
  halfHeat_transition.measurable.comp (ht.prodMk (hx.prodMk hy))

theorem planar_heat {t : ℝ} (ht : 0 < t) (x y : Plane) :
    heat t x y = ENNReal.ofReal ((2 * π * t)⁻¹ *
      exp (-(∑ i, (x i - y i) ^ 2)/(2*t))) := by
  rw [heat_eq,inv_pow,Real.sq_sqrt (by positivity)]

theorem planar_symm (t : ℝ) (x y : Plane) : heat t x y = heat t y x := by
  rw [heat_eq,heat_eq]
  simp_rw [show ∀ i, (x i - y i)^2 = (y i - x i)^2 from fun i => by ring]

theorem heat_mass_left {t : ℝ} (ht : 0 < t) (x : Plane) : (∫⁻ y, heat t y x) = 1 := by
  simp_rw [fun y => planar_symm t y x,heat_lintegral_eq_one ht]

/-- The exact factor `(4πt)⁻¹` multiplying the heat density at half time. -/
theorem heat_square {t : ℝ} (ht : 0 < t) (x y : Plane) :
    heat t x y ^ 2 = heatUnit * ENNReal.ofReal t⁻¹ * halfHeat t x y := by
  rw [planar_heat ht,halfHeat,planar_heat (by positivity),heatUnit,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow,sq (exp _),← exp_add]
  have he (a : ℝ) : -a/(2*t) + -a/(2*t) = -a/(2*(t/2)) := by ring_nf
  rw [he]
  field_simp
  norm_num

theorem reciprocal_zero (δ : Row) : reciprocal 0 δ = 1 := by simp [reciprocal]

theorem reciprocal_succ (n : ℕ) (δ : Row) :
    reciprocal (n+1) δ = reciprocal n (rest δ) * ENNReal.ofReal (δ 0)⁻¹ := by
  rw [reciprocal,prod_range_succ']
  rfl

theorem shape_point_step (n : ℕ) (t : ℝ) (u : Row) :
    shape .point (n+1) t u = shape .point n (u 0) (rest u) *
      (heatUnit * ENNReal.ofReal (t-u 0)⁻¹) := by
  rw [shape,shape,lengths,reciprocal_succ,rest_push,push_zero,pow_succ]
  ring

theorem shape_free_step (n : ℕ) (t : ℝ) (u : Row) :
    shape .free (n+1) t u = shape .point n (u 0) (rest u) := by
  rw [shape,shape,lengths,rest_push,Nat.add_sub_cancel]

theorem traceRow_square (g : ℝ × Plane → ℝ≥0∞)
    {n : ℕ} {u : Row} {q : ℝ × Plane} (hu : descending n q.1 u) (w : ℕ → Plane) :
    traceRow heat g n q u w ^ 2 =
      shape .point n q.1 u * traceRow halfHeat (fun x => g x ^ 2) n q u w := by
  induction n generalizing q u w with
  | zero => simp [traceRow,shape,reciprocal_zero]
  | succ n ih =>
    rw [traceRow,traceRow,mul_pow,ih (q := (u 0,w 0)) hu.2,heat_square (sub_pos.mpr hu.1.2),
      shape_point_step]
    ring

theorem traceRow_measurable {g : ℝ × Plane → ℝ≥0∞} (hg : Measurable g)
    (n : ℕ) (q : ℝ × Plane) (u : Row) :
    Measurable (traceRow heat g n q u) :=
  measurable_traceRow (measurable_heat (d:=2)) hg n measurable_const measurable_const measurable_id

theorem traceRow_bound {g : ℝ × Plane → ℝ≥0∞} {G : ℝ≥0∞}
    (hg : ∀ q, 0 < q.1 → g q ≤ G) {n : ℕ} {u : Row} {q : ℝ × Plane}
    (ht : 0 < q.1) (hu : descending n q.1 u) (w : ℕ → Plane) :
    traceRow halfHeat (fun x => g x ^ 2) n q u w ≤
      G ^ 2 * traceRow halfHeat (fun _ => 1) n q u w := by
  induction n generalizing q u w with
  | zero => simpa [traceRow] using pow_le_pow_left' (hg q ht) 2
  | succ n ih =>
    rw [traceRow,traceRow,← mul_assoc]
    exact mul_le_mul' (ih (q := (u 0,w 0)) hu.1.1 hu.2 _) le_rfl

theorem halfHeat_flat : IsHarmonic halfHeat volume 0 (fun _ => 1) where
  measurable := measurable_const
  lintegral_eq s r x _ hsr := by
    simp only [mul_one]
    exact halfHeat_transition.lintegral_eq_one _ x (sub_pos.mpr hsr)

theorem point_square {g : ℝ × Plane → ℝ≥0∞} {G : ℝ≥0∞}
    (hg : ∀ q, 0 < q.1 → g q ≤ G) {n : ℕ} {u : Row} {q : ℝ × Plane}
    (ht : 0 < q.1) (hu : descending n q.1 u) :
    (∫⁻ w, traceRow heat g n q u w ^ 2 ∂rowLaw volume n) ≤
      G ^ 2 * shape .point n q.1 u := by
  have hm : Measurable (traceRow halfHeat (fun _ => 1) n q u) :=
    measurable_traceRow halfHeat_transition.measurable measurable_const _ measurable_const
      measurable_const measurable_id
  simp_rw [traceRow_square g hu]
  refine (lintegral_mono (fun w =>
    mul_le_mul' le_rfl (traceRow_bound hg ht hu w))).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (by exact measurable_const.mul hm),lintegral_const_mul _ hm,
    traceRow_mass halfHeat_transition halfHeat_flat hu,mul_one,mul_comm]

end NonlinearEW.Positive
