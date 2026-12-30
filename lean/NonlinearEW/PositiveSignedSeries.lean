import NonlinearEW.PositiveSigned

/-!
# Uniform summation of the signed error

The geometric ratio accounts for the two factors of two per visit,
one for each of the signed coefficient and the inserted difference.
-/
open MeasureTheory StablePAM Real Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def badRate (c α κ M T q : ℝ) := c * badConstant q T * κ * M ^ (1+q-α)

def minimumCap (T G : ℝ) := max 1 ((8 * badConstant 0 T * G)^2)

def signedFactor (e : Ends) (τ T : ℝ) := if e = .free then T * τ^2 else τ

theorem badRate_nonneg {α κ M T c q : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ κ)
    (hM : 0 < M) (hT : 0 < T) (hq : q < 1) :
    0 ≤ badRate c α κ M T q := by
  have hx := badConstant_pos hq hT
  unfold badRate
  positivity

theorem weighted_bad_tsum {α κ M T c q : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hc : 0 ≤ c) (hk : 0 ≤ κ) (hM : 0 < M) (hT : 0 < T)
    (hr : badRate c α κ M T q < 1) (e : Ends) :
    (∑' k : ℕ, ENNReal.ofReal c ^ (k+1) * ENNReal.ofReal (badBound e (k+1) α κ M T q)) =
      ENNReal.ofReal (badFactor e (2-α) T * ((2-α)/(α-1-q)) *
        (badRate c α κ M T q / (1 - badRate c α κ M T q))) := by
  let r := badRate c α κ M T q
  let f := badFactor e (2-α) T * ((2-α)/(α-1-q))
  have hτ := sub_pos.mpr hb
  have hq : 0 < α-1-q := by linarith
  have hf : 0 ≤ f := mul_nonneg (badFactor_pos e hτ hT).le (by positivity)
  have hr₀ : 0 ≤ r := badRate_nonneg hc hk hM hT (by linarith)
  have hs := (hasSum_geometric_of_lt_one hr₀ hr).mul_left (f*r)
  calc
    _ = ∑' k : ℕ, ENNReal.ofReal (f*r*r^k) := by
      refine tsum_congr fun k => ?_
      rw [← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (pow_nonneg hc _),
        mul_assoc f,← pow_succ']
      unfold f r badRate badBound
      simp only [mul_pow]
      congr 1
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,
        hs.tsum_eq, mul_assoc f,← div_eq_mul_inv]

theorem weighted_bad_tsum_le {α κ M T c q : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hc : 0 ≤ c) (hk : 0 ≤ κ) (hM : 0 < M) (hT : 0 < T)
    (hr : badRate c α κ M T q ≤ 1/2) (e : Ends) :
    (∑' k : ℕ, ENNReal.ofReal c ^ (k+1) * ENNReal.ofReal (badBound e (k+1) α κ M T q)) ≤
      ENNReal.ofReal (badFactor e (2-α) T * ((2-α)/(α-1-q)) *
        (2 * badRate c α κ M T q)) := by
  have hτ := sub_pos.mpr hb
  have hq : 0 < α-1-q := by linarith
  have hf := badFactor_pos e hτ hT
  have hr₀ : 0 ≤ badRate c α κ M T q := badRate_nonneg hc hk hM hT (by linarith)
  rw [weighted_bad_tsum ha hb hc hk hM hT (by linarith : badRate c α κ M T q < 1) e]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by linarith : 0 < 1 - badRate c α κ M T q)]
  nlinarith

theorem minimumCap_one (T G : ℝ) : 1 ≤ minimumCap T G := le_max_left _ _

theorem badRate_four {α κ M T G : ℝ} (ha : 3/2 ≤ α) (hk : 0 ≤ κ) (hG : κ ≤ G)
    (hM : minimumCap T G ≤ M) (hT : 0 < T) :
    badRate 4 α κ M T 0 ≤ 1/2 := by
  have h := (minimumCap_one T G).trans hM
  have hm := zero_lt_one.trans_le h
  have hsg := Real.sqrt_pos.mpr hm
  have hc := badConstant_pos (show (0:ℝ) < 1 by norm_num) hT
  have he : 8 * badConstant 0 T * G ≤ √M :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hM)
  have hp : M ^ (1+0-α) ≤ (√M)⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hm.le]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  unfold badRate
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ hsg]
  nlinarith [mul_le_mul_of_nonneg_left hG hc.le]

theorem signedFactor_eq (e : Ends) (τ T : ℝ) :
    signedFactor e τ T = badFactor e τ T * τ := by
  unfold signedFactor badFactor
  split <;> ring

theorem four_bad_tsum {α κ M T G : ℝ} (ha : 3/2 ≤ α) (hb : α < 2)
    (hk : 0 ≤ κ) (hG : κ ≤ G) (hM : minimumCap T G ≤ M) (hT : 0 < T) (e : Ends) :
    (∑' k : ℕ, (4:ℝ≥0∞) ^ (k+1) * ENNReal.ofReal (badBound e (k+1) α κ M T 0)) ≤
      ENNReal.ofReal (16 * badConstant 0 T * κ * M ^ (1-α) * signedFactor e (2-α) T) := by
  have hm := zero_lt_one.trans_le ((minimumCap_one T G).trans hM)
  have h := weighted_bad_tsum_le (by linarith : 1+0 < α) hb (by norm_num : (0:ℝ) ≤ 4)
    hk hm hT (badRate_four ha hk hG hM hT) e
  rw [ENNReal.ofReal_ofNat] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hτ := sub_pos.mpr hb
  have hf := badFactor_pos e hτ hT
  have hr₀ : 0 ≤ badRate 4 α κ M T 0 := badRate_nonneg (by norm_num) hk hm hT (by norm_num)
  have hq : (2-α)/(α-1-0) ≤ 2 * (2-α) := by
    rw [div_le_iff₀ (by linarith : 0 < α-1-0)]
    nlinarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hf.le)
    (show 0 ≤ 2 * badRate 4 α κ M T 0 by positivity)).trans (le_of_eq ?_)
  rw [badRate,signedFactor_eq,add_zero]
  ring


/-- Uniform bound on the signed part of the comparison formula. -/
theorem heat_mobius_sum {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hg : IsHarmonic heat volume 0 g)
    {α β b L t T κ G : ℝ} (ha : 3/2 ≤ α) (ha' : α < 2)
    (hβ : 0 < β) (hb : 0 ≤ b) (hM : minimumCap T G ≤ β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hG : κ ≤ G) (x : Fin d → ℝ) (e : Ends) :
    (∑' n : ℕ, 2^(n+1) * ∫⁻ p, Ordered.heatProduct (weight β b L) 0 g (n+1) (t,x) p *
        ‖Ordered.mobius (atomChi e (2-α) (β*L) t β) (n+1) p‖ₑ
      ∂Ordered.simplex (intensity d α) (n+1) t) ≤
      g (t,x) * ENNReal.ofReal
        (16 * badConstant 0 T * κ * (β*L) ^ (1-α) * signedFactor e (2-α) T) := by
  have ha₀ : 0 < α := by linarith
  have hκ : 0 ≤ κ := by
    have hp : 0 < κ * (2-α)^2 := hk ▸ (by positivity : 0 < α * β^α)
    exact (pos_of_mul_pos_left hp (sq_nonneg _)).le
  refine le_trans ?_ (mul_le_mul' le_rfl (four_bad_tsum ha ha' hκ hG hM (ht.trans_le hT) e))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have h := heat_mobius hg (by linarith) ha' hβ hb ((minimumCap_one T G).trans hM) ht hT hk
    (Nat.succ_pos n) x e
  refine (mul_le_mul' le_rfl h).trans (le_of_eq ?_)
  rw [show (4:ℝ≥0∞) = 2*2 by norm_num,mul_pow]
  simp only [Nat.succ_eq_add_one]
  ring

end NonlinearEW.Positive
