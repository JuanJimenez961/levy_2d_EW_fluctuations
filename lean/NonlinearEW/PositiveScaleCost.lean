import NonlinearEW.PositiveScale

/-!
# First moments after matching the two normalizations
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


theorem scaled_upper (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (w : Region κ (β*L) (2-α) T G ρ) :
    Normal.v P (scaled hN h g w) ≤ T * ceilingCoeff G ρ * U := by
  have hs := h.free_family g w
  have hv := hs.variance hN
  simp only [Ordered.SecondSeries.value,add_sub_cancel_left] at hv
  have hz := tsum_le_tsum (fun n => h.freeKernel_bound g n)
  rw [ENNReal.tsum_mul_right] at hz
  have hh := hz.trans (mul_le_mul_left (free_series_bound h.upper h.strength h.cap_pos le_rfl
    w.horizon.le w.inside w.denominator) _)
  have ht := w.horizon
  have hτ := h.tau
  have hk := w.lambda
  have hu := g.energy
  have hc := enlargedC_nonneg w.inside w.denominator
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hu] at he
  unfold scaled
  rw [v_scale,inv_pow,Real.sq_sqrt (by positivity)]
  change _ * (∫ ω, Ordered.series hN hs.orders ω ^ 2 ∂P) ≤ _
  rw [hv]
  refine (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (κ*(2-α))⁻¹ by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w.unrestricted_ceiling ht.le) hu)
  unfold unrestrictedCoeff
  field_simp

def absLevel (T G ρ U : ℝ) := Real.sqrt (T * ceilingCoeff G ρ * U) + 1

theorem absLevel_pos (T G ρ U : ℝ) : 0 < absLevel T G ρ U := by
  unfold absLevel
  positivity

theorem scaled_abs (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (w : Region κ (β*L) (2-α) T G ρ) :
    (∫ ω, |scaled hN h g w ω| ∂P) ≤ absLevel T G ρ U := by
  refine integrable_abs_from_v (scaled_L2 hN h g w) (absLevel_pos ..)
    ((scaled_upper hN h g w).trans ?_)
  have hn := mul_nonneg (mul_nonneg w.horizon.le (ceilingCoeff_pos G ρ).le) g.energy
  unfold absLevel
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (T * ceilingCoeff G ρ * U)]

omit [IsProbabilityMeasure P] in
theorem rescale_l1 {X Y : Ω → ℝ} (hx : Integrable X P) (hy : Integrable Y P)
    {a s r A C D V : ℝ} (hr : r = s/a) (hs : 0 < s)
    (hr' : |r| ≤ 2) (hd : |r-1| ≤ D)
    (hX : (∫ ω, |X ω - Y ω| ∂P) ≤ A) (hC : A/s ≤ C)
    (hY : (∫ ω, |s⁻¹ * Y ω| ∂P) ≤ V) :
    (∫ ω, |X ω / a - s⁻¹ * Y ω| ∂P) ≤ 2*C + D*V := by
  have hD := (abs_nonneg _).trans hd
  have hi := (hx.div_const a).sub (hy.const_mul s⁻¹)
  have hi₁ := (hx.sub hy).abs.const_mul (2*s⁻¹)
  have hi₂ := (hy.const_mul s⁻¹).abs.const_mul D
  refine (integral_mono hi.abs (hi₁.fun_add hi₂) ?_).trans ?_
  · intro ω
    change |X ω / a - s⁻¹ * Y ω| ≤ 2*s⁻¹ * |X ω - Y ω| + D * |s⁻¹ * Y ω|
    rw [show X ω / a - s⁻¹ * Y ω =
      r*(s⁻¹*(X ω-Y ω)) + (r-1)*(s⁻¹*Y ω) by
        rw [hr,div_eq_mul_inv,div_eq_mul_inv]
        field_simp
        ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul (r-1),mul_assoc]
    refine add_le_add ((mul_le_mul_of_nonneg_right hr' (abs_nonneg _)).trans_eq ?_)
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    rw [abs_mul,abs_of_pos (inv_pos.mpr hs)]
  · rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2*s⁻¹)).trans
      (by rw [mul_assoc,inv_mul_eq_div]; exact mul_le_mul_of_nonneg_left hC (by norm_num)))
      (mul_le_mul_of_nonneg_left hY hD)

theorem scale_first {A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hk : 0 < κ) (ht : 0 < τ) (hu : κ*τ ≤ 1) :
    A * (testConstant T * κ * τ^2) / √(κ*τ) ≤ A * testConstant T * τ := by
  have hp := Real.sqrt_pos_of_pos (mul_pos hk ht)
  have hs := Real.sq_sqrt (mul_pos hk ht).le
  have hh := Real.sqrt_le_one.mpr hu
  have hc := testConstant_pos hT
  rw [div_le_iff₀ hp]
  calc
    _ = A * testConstant T * τ * (√(κ*τ)*√(κ*τ)) := by rw [← sq,hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hh) (by positivity)

end NonlinearEW.Positive
