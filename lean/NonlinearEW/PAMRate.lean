import NonlinearEW.PAMComparison

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-- Minimizes the product of the two poles at a fixed α. -/
def mid (α : ℝ) := (α+2)/2

theorem mid_left (h₂ : α<2) : α < mid α := by unfold mid; linarith
theorem mid_right (h₂ : α<2) : mid α < 2 := by unfold mid; linarith

def strength (α β : ℝ) := α * β^α

def factor (α t : ℝ) := 16 * (heatChaosHp 2 (mid α) * t^(2-mid α))

theorem strength_pos (hα : 1<α) (hβ : 0<β) : 0 < strength α β :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos hβ _)

theorem height_eq (hβ : 0<β) (h₁ : β≤1) : cutHeight β = β⁻¹ :=
  max_eq_right ((one_le_inv₀ hβ).mpr h₁)

/-- The mark cost is exact at the moving cutoff, even for β exponentially small. -/
theorem mark_eq (hβ : 0<β) (h₁ : β≤1) (p α : ℝ) :
    β^p * (cutHeight β)^(p-α) = β^α := by
  rw [height_eq hβ h₁, Real.inv_rpow hβ.le, Real.rpow_sub hβ, inv_div]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ p).ne'

theorem mass_eq (hβ : 0<β) (h₁ : β≤1) (α : ℝ) :
    massTop α β (cutHeight β) = strength α β / (α-1) := by
  have he := mark_eq hβ h₁ 1 α
  rw [Real.rpow_one] at he
  unfold massTop strength
  rw [← he]
  ring

theorem cost_eq (hβ : 0<β) (h₁ : β≤1) (α t : ℝ) :
    cost α β (mid α) t = factor α t * g α (strength α β) := by
  have hL : mid α - α = (2-α)/2 := by unfold mid; ring
  have hR : 2 - mid α = (2-α)/2 := by unfold mid; ring
  unfold factor cost strength g
  rw [mul_assoc α _ ((cutHeight β)^(mid α-α)), mark_eq hβ h₁, hL,hR]
  by_cases hz : 2-α=0
  · simp [hz]
  field_simp
  ring

def errorFactor (C M t α : ℝ) :=
  2*C * (4*((2-α)^2/(α-1)*t)*M +
    factor α t * (4*M) + 4*(factor α t * (4*(1+M)^2)))

theorem Data.error_eq (D : Data) (hβ : 0<β) (h₁ : β≤1) (α : ℝ) (h₂ : α<2) :
    D.errorCost α β (mid α) =
    errorFactor D.f.C D.o.C D.o.time α * g α (strength α β) := by
  have hm : D.m.size = D.o.C := rfl
  have hn : D.n.size = D.o.C := rfl
  unfold errorCost errorFactor amount
  rw [cost_eq hβ h₁,mass_eq hβ h₁,hm,hn]
  have hg : (2-α)^2 * g α (strength α β) = strength α β :=
    mul_div_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr h₂).ne')
  rw [show strength α β / (α-1) = (2-α)^2 * g α (strength α β) / (α-1) by rw [hg]]
  ring


/-- The deterministic factor at the limit. -/
theorem factor_two (t : ℝ) : factor 2 t = 4/Real.pi := by
  rw [factor,show mid 2 = 2 by unfold mid; norm_num, Hp_plane, sub_self,Real.rpow_zero]
  ring

section Limits
variable {α β : ℕ → ℝ}

theorem factor_limit (h : Tendsto α atTop (𝓝 2)) {t : ℝ} (ht : 0<t) :
    Tendsto (fun n => factor (α n) t) atTop (𝓝 (factor 2 t)) := by
  have hj : Tendsto (fun n => mid (α n)) atTop (𝓝 2) := by
    simpa [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have ht' := (tendsto_const_nhds (x:=t)).rpow (hj.const_sub 2) (Or.inl ht.ne')
  have hh := ((tendsto_Hp_plane hj).mul ht').const_mul 16
  rw [factor_two]
  simpa only [factor,sub_self,Real.rpow_zero,mul_one,show 16*(1/(4*Real.pi)) = 4/Real.pi by ring] using hh

theorem error_factor_limit (h : Tendsto α atTop (𝓝 2)) {t : ℝ} (ht : 0<t)
    (C M : ℝ) :
    Tendsto (fun n => errorFactor C M t (α n)) atTop (𝓝 (errorFactor C M t 2)) := by
  have hj := factor_limit h ht
  have hk := ((h.const_sub 2).pow 2).div (h.sub_const 1) (by norm_num)
  unfold errorFactor
  exact ((((hk.mul_const t).const_mul 4).mul_const M).add (hj.mul_const (4*M))
    |>.add ((hj.mul_const (4*(1+M)^2)).const_mul 4)).const_mul _

theorem g_limit {k : ℕ → ℝ} (h₂ : ∀ n, α n<2) (h : Tendsto α atTop (𝓝 2)) {b : ℝ}
    (hc : Tendsto (fun n => cubicRatio (α n) (k n)) atTop (𝓝 b)) :
    Tendsto (fun n => g (α n) (k n)) atTop (𝓝 0) := by
  have ht := hc.mul (h.const_sub 2)
  rw [sub_self,mul_zero] at ht
  refine ht.congr fun n => ?_
  dsimp only [g,cubicRatio]
  have hn := (sub_pos.mpr (h₂ n)).ne'
  field_simp

theorem strength_limit {k : ℕ → ℝ} (h₂ : ∀ n, α n<2) (h : Tendsto α atTop (𝓝 2)) {b : ℝ}
    (hg : Tendsto (fun n => g (α n) (k n)) atTop (𝓝 b)) :
    Tendsto k atTop (𝓝 0) := by
  have ht := hg.mul ((h.const_sub 2).pow 2)
  norm_num at ht
  exact ht.congr fun n => div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr (h₂ n)).ne')

theorem beta_small {β : ℕ → ℝ} (ha : ∀ n, 1<α n)
    (hs : Tendsto (fun n => strength (α n) (β n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, β n ≤ 1 := by
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra! hx
  have hα := ha n
  have he := Real.one_le_rpow hx.le (zero_lt_one.trans hα).le
  exact hn.not_ge (one_le_mul_of_one_le_of_one_le hα.le he)

theorem cost_limit (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2)
    (hβ : ∀ n, 0<β n) (h : Tendsto α atTop (𝓝 2)) {t : ℝ} (ht : 0<t) {b : ℝ}
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 b)) :
    Tendsto (fun n => cost (α n) (β n) (mid (α n)) t) atTop (𝓝 (4/Real.pi * b)) := by
  have he := (factor_limit h ht).mul hg
  rw [factor_two] at he
  apply he.congr'
  filter_upwards [beta_small ha (strength_limit h₂ h hg)] with n hn
  exact (cost_eq (hβ n) hn _ _).symm

end Limits

end White
end NonlinearEW
