import NonlinearEW.OrderedPowerVariance

/-!
# Strict improvement of the tentative bridge bound

The inequality for a truncated fractional power is integrated before
sending the truncation to infinity. Only the comparison variable needs
a second moment.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}
open Finset
open NonlinearEW.Positive (delta delta_inversion)
variable {H : Env (Fin 2 → ℝ) → ℝ} {u : ℝ≥0∞}
open NonlinearEW.Positive (badBound badRate bridgeConstant)
attribute [local irreducible] response D profileVersion
variable {ρ D₀ : ℝ}
variable {V : ℝ} {X Y F : Ω → ℝ}

lemma power_product {X Y r R : ℝ} (hX : 0 ≤ X) (hr : 1 < r) (hr' : r ≤ 2) (hR : 0 ≤ R) :
    2 * (Y * min (X^(r-1)) R) ≤ Y^2 + 1 + X * min (X^(r-1)) R := by
  let F := min (X^(r-1)) R
  have hf : 0 ≤ F := le_min (Real.rpow_nonneg hX _) hR
  have hs : F^2 ≤ 1 + X * F := by
    rcases le_total X 1 with hx|hx
    · have : F ≤ 1 := min_le_of_left_le (Real.rpow_le_one hX hx (sub_nonneg.mpr hr.le))
      nlinarith [mul_nonneg hX hf]
    · have : F ≤ X := min_le_of_left_le (Real.rpow_le_self_of_one_le hx (by linarith))
      nlinarith
  change 2 * (Y*F) ≤ Y^2 + 1 + X*F
  nlinarith [sq_nonneg (Y-F)]

theorem power_product_bound (hy : MemLp Y 2 P)
    (hx : Integrable (fun ω => X ω * F ω) P) (hf : Integrable (fun ω => Y ω * F ω) P)
    (hs : ∀ ω, 2 * (Y ω * F ω) ≤ Y ω ^ 2 + 1 + X ω * F ω)
    (hv : (∫ ω, Y ω ^ 2 ∂P) ≤ V + 1)
    (he : |∫ ω, (Y ω - X ω) * F ω ∂P| ≤ D₀ / 8) (hD : 4 * (V+2) ≤ D₀) :
    (∫ ω, X ω * F ω ∂P) ≤ D₀ / 2 := by
  have hi : Integrable (fun ω => Y ω ^ 2 + 1) P := hy.integrable_sq.add (integrable_const _)
  have hb := integral_mono (hf.const_mul 2) (hi.add hx) hs
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add hi hx,integral_add hy.integrable_sq (integrable_const _),
    integral_const,probReal_univ,one_smul] at hb
  simp_rw [sub_mul] at he
  rw [integral_sub hf hx,abs_le] at he
  linarith [he.1]

omit [IsProbabilityMeasure P] in
theorem remove_truncation (hm : Measurable X) (hx : ∀ ω, 0 ≤ X ω) (hr : 1 < r)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun ω => X ω * min ((X ω)^(r-1)) R) P)
    (hb : ∀ R : ℝ, 0 ≤ R → (∫ ω, X ω * min ((X ω)^(r-1)) R ∂P) ≤ V) :
    (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal V := by
  let f := fun (i : ℕ) (ω : Ω) => ENNReal.ofReal (X ω * min ((X ω)^(r-1)) i)
  have hf : ∀ i, Measurable (f i) := fun i =>
    (hm.mul ((hm.pow_const _).min measurable_const)).ennreal_ofReal
  have hmono : Monotone f := by
    intro i j hij ω
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (Nat.cast_le.mpr hij)) (hx ω))
  have hlim (ω : Ω) : ‖X ω‖ₑ ^ r ≤ ⨆ i, f i ω := by
    obtain ⟨i,hi⟩ := exists_nat_ge ((X ω)^(r-1))
    refine le_trans (le_of_eq ?_) (le_iSup (fun i => f i ω) i)
    unfold f
    rw [min_eq_left hi,Real.eNorm_eq_ofReal (hx ω), ENNReal.ofReal_rpow_of_nonneg
      (hx ω) (zero_le_one.trans hr.le)]
    exact congrArg ENNReal.ofReal (by
      simpa only [add_sub_cancel,add_sub_cancel_left,Real.rpow_one,show 1+(r-1)=r by ring]
        using Real.rpow_add_of_nonneg (hx ω) zero_le_one (sub_nonneg.mpr hr.le))
  refine (lintegral_mono hlim).trans ?_
  rw [lintegral_iSup hf hmono]
  refine iSup_le fun i => ?_
  have hi' := hi i (Nat.cast_nonneg _)
  have he := ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun ω => mul_nonneg (hx ω)
      (le_min (Real.rpow_nonneg (hx ω) _) (Nat.cast_nonneg _)))
  exact he.symm.trans_le (ENNReal.ofReal_le_ofReal (hb i (Nat.cast_nonneg _)))

theorem PowerBand.improve (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hX : BridgeBound N P (weight β b L) (mass α β b L) T r (ENNReal.ofReal D₀))
    (hs : PowerStep α κ (β*L) T r D₀) (hD : 4 * (bridgeVariance G ρ T + 2) ≤ D₀)
    (ht : 0 < t) (hT : t ≤ T) (x y : Fin 2 → ℝ) :
    (∫⁻ ω, ‖bridgeX α β b L t x y (N ω)‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (D₀ / 2) := by
  let X := fun ω => bridgeX α β b L t x y (N ω)
  let Y := fun ω => bridgeY α β b L t x y (N ω)
  have hx := h.X_integrable hN ht x y
  obtain ⟨hy,hv⟩ := h.Y_square hN ht hT x y
  have hi (R : ℝ) (hR : 0 ≤ R) :
      Integrable (fun ω => X ω * bridgeF α β b L t x y r R (N ω)) P :=
    mul_observable hx bridgeF_meas (bridgeF_bound hR)
  refine remove_truncation (X:=X) (bridgeX_meas.comp N.measurable)
    (fun _ => bridgeX_nonneg _) hs.exponent hi ?_
  intro R hR
  refine power_product_bound (X:=X) (Y:=Y) (F:=fun ω => bridgeF α β b L t x y r R (N ω))
    hy (hi _ hR) (mul_observable (hy.integrable (by norm_num)) bridgeF_meas
      (bridgeF_bound hR)) (fun ω => ?_) hv (h.comparison hN hX hs hR ht hT x y) hD
  exact power_product (bridgeX_nonneg _) hs.exponent (hs.below.trans h.upper).le hR

end NonlinearEW.Ordered
