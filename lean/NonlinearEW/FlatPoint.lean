import NonlinearEW.FlatPower

/- Pointwise check of the g=0 case for the same measurable field as Flat.joint_limit. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set NonlinearEW NonlinearEW.White
open scoped Topology ENNReal
noncomputable section
namespace NonlinearEW.Flat

private lemma power_eps (x p δ : ℝ) (hp : 1 < p) (hp2 : p < 2) (he : 0 < δ) :
    |x| ≤ δ + (1 + δ⁻¹)*|x|^p := by
  have h0 : 0 ≤ |x|^p := by positivity
  by_cases ht : |x| ≤ δ
  · exact ht.trans (le_add_of_nonneg_right (by positivity))
  have h1 : 0 < |x| := he.trans (not_le.mp ht)
  rcases le_total 1 |x| with h|h
  · have h' := Real.rpow_le_rpow_of_exponent_le h hp.le
    rw [Real.rpow_one] at h'
    nlinarith [mul_nonneg (inv_pos.mpr he).le h0]
  · have h' := Real.rpow_le_rpow_of_exponent_ge h1 h hp2.le
    rw [Real.rpow_two] at h'
    have hx : |x| ≤ δ⁻¹ * |x|^p := (le_inv_mul_iff₀ he).mpr (by nlinarith)
    nlinarith

theorem flat_point_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Kernel Ω Profile.Z} [IsSFiniteKernel N]
    {α β p T δ : ℝ} (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 < β)
    (hp : α < p) (hp2 : p < 2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) (he : 0 < δ) :
    (∫ ω, |Profile.flat.full N α β q ω - 1| ∂P) ≤
        δ + (1 + δ⁻¹) * amount Profile.flat α β p T := by
  let m := Profile.flat
  let F := fun k ω => ENNReal.ofReal |m.step N α β q k ω - 1|
  let C := 1 + δ⁻¹
  have hC : 1 ≤ C := le_add_of_nonneg_right (inv_pos.mpr he).le
  have hC' : 0 ≤ C := by positivity
  have ha' := amount_nn m ha hβ.le hp hp2 (hq.trans ht)
  have h1 : m.real q = 1 := by simp [m,Profile.real,Profile.flat]
  have hFm (k) : Measurable (F k) :=
    ((meas_top_real m α β (invLevel k) N q).sub_const 1).norm.ennreal_ofReal
  have hB (k : ℕ) : (∫⁻ ω, F k ω ∂P) ≤ ENNReal.ofReal (δ + C * amount m α β p T) := by
    let H := fun ω => m.budget α β (invLevel k) p (N ω) q
    have hm : Measurable H := budget_meas m q
    have hh : ∀ ω, F k ω ≤ ENNReal.ofReal δ + ENNReal.ofReal C * ENNReal.ofReal (H ω) := by
      intro ω
      have hpos : 0 ≤ H ω := budget_nn _ _ _ _ _ _ _
      rw [← ENNReal.ofReal_mul hC', ← ENNReal.ofReal_add he.le (mul_nonneg hC' hpos)]
      apply ENNReal.ofReal_le_ofReal
      let U := (m.band α β (invLevel k) (N ω) q).toReal
      let V := m.step N α β q k ω
      have lower : |V-U| + |U-1|^p ≤ H ω := by
        unfold H Profile.budget
        rw [h1]
        dsimp only [U,V,Profile.step]
        have t0 : 0 ≤ |(m.band α β (invLevel k) (N ω) q).toReal-1|^p := by positivity
        linarith only [t0, abs_nonneg (m.first α (weightTop β (invLevel k)) (N ω) q -
          m.first α (weight β (invLevel k) (cutHeight β)) (N ω) q),
          abs_nonneg ((m.band α β (invLevel k) (N ω) q).toReal - 1 -
          m.first α (weight β (invLevel k) (cutHeight β)) (N ω) q)]
      have hx : |U-1| ≤ δ + C*|U-1|^p := power_eps _ _ _ (ha.trans hp) hp2 he
      change |V-1| ≤ δ+C*H ω
      linarith only [abs_sub_le V U 1, hx, mul_le_mul_of_nonneg_left lower hC',
        mul_le_mul_of_nonneg_right hC (abs_nonneg (V-U))]
    refine (lintegral_mono hh).trans ?_
    rw [lintegral_add_right _ (show Measurable (fun ω => ENNReal.ofReal C * ENNReal.ofReal (H ω)) from measurable_const.mul hm.ennreal_ofReal),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const,
      measure_univ, mul_one, ENNReal.ofReal_add he.le (mul_nonneg hC' ha'),
      ENNReal.ofReal_mul hC']
    exact add_le_add le_rfl (mul_le_mul_right
      (budget_bound m hN ha hβ.le (invLevel_pos k) (inverse_le β k) hp hp2 hc q hq ht) _)
  have htend := m.step_ae hN ha hβ.le hq
  have hfull : (∫⁻ ω, ENNReal.ofReal |m.full N α β q ω - 1| ∂P) ≤
      ENNReal.ofReal (δ + C * amount m α β p T) := by
    apply le_trans _ ((lintegral_liminf_le (μ:=P) (u:=atTop) hFm).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hB).frequently))
    apply lintegral_mono_ae
    filter_upwards [htend] with ω hω
    exact (ENNReal.tendsto_ofReal (hω.sub_const 1).abs).liminf_eq.ge
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
        ((m.full_at q).sub_const 1).norm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfull).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg he.le (mul_nonneg hC' ha')))

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

/-- Uniformity is outside the expectation, over deterministic space-time points. -/
theorem flat_point_uniform (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hsmall : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0))
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x : Space 2,
      (∫ ω, |Profile.flat.full (N n) (α n) (β n) (t,x) ω - 1| ∂P n) < ε := by
  have hg := (Flat.weak_iff ha hb hβ h).mpr hsmall
  have hc := cost_limit ha hb hβ h hT hg
  rw [mul_zero] at hc
  have hs := strength_limit hb h hg
  have hm : Tendsto (fun n => massTop (α n) (β n) (cutHeight (β n))) atTop (𝓝 0) := by
    have hl := hs.div (h.sub_const 1) (by norm_num)
    rw [zero_div] at hl
    apply hl.congr'
    filter_upwards [beta_small ha hs] with n hn
    exact (mass_eq (hβ n) hn _).symm
  have hA : Tendsto (fun n => amount Profile.flat (α n) (β n) (mid (α n)) T)
      atTop (𝓝 0) := by
    unfold amount
    simpa only [zero_mul, mul_zero, add_zero] using
      ((((hm.mul_const T).const_mul 4).mul_const Profile.flat.size).add
        (hc.mul_const (4*Profile.flat.size))).add
          ((hc.mul_const (4*(1+Profile.flat.size)^2)).const_mul 4)
  have hlim := (hA.const_mul (1+(ε/2)⁻¹)).const_add (ε/2)
  rw [mul_zero,add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_lt_self hε)),
    hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with n hn hn'
  intro t ht ht' x
  exact (flat_point_bound (hN n) (ha n) (hβ n) (mid_left (hb n)) (mid_right (hb n))
    hn'.le (t,x) ht ht' (half_pos hε)).trans_lt hn

end NonlinearEW.Flat
