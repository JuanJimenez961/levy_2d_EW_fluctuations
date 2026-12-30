import NonlinearEW.SobolevVersion

/-!
# Local negative Sobolev convergence from pointwise first moments

We interpolate the first moment with a uniform higher moment, before
integrating against the fixed spatial cutoff. This permits an intermediate
exponent strictly inside the full open range of the embedding.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar

variable {e r s : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {φ : Cutoff Space2} {u v : Ω → Space 2 → ℝ} {X Y : Ω → H^{s}(Space2)}

lemma range_eventually (hr : 0 < r) : ∀ᶠ e in 𝓝[<] (2:ℝ), Range e r := by
  have h : ContinuousAt (fun e : ℝ => 2/e - 1) 2 := by fun_prop (disch:=norm_num)
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 2))
  filter_upwards [ht.eventually (gt_mem_nhds (by simpa using hr)),
    (lt_mem_nhds (show (1:ℝ)<2 by norm_num)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e h₁ h₂ h₃
  exact ⟨h₂,h₃,h₁⟩

lemma ranges (hr : 0 < r) :
    ∃ ℓ e, Range ℓ r ∧ Range e r ∧ ℓ < e := by
  obtain ⟨ℓ,hℓ⟩ := (range_eventually hr).exists
  obtain ⟨e,he,hle⟩ := ((range_eventually hr).and
    ((lt_mem_nhds hℓ.hi).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ℓ,e,hℓ,he,hle⟩

variable [IsProbabilityMeasure P] {B : ℝ≥0∞} {ℓ : ℝ}

lemma Range.version (h : Range e r) (φ : Cutoff Space2) (hu : Measurable (uncurry u))
    (hB : B < ∞) (hb : ∀ x, (∫⁻ ω, ‖u ω x‖ₑ^e ∂P) ≤ B) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ u X :=
  h.version_of_mass hu ((mass_le φ hu h.pos.le hb).trans_lt
    (ENNReal.mul_lt_top (windowMass_lt_top φ h.pos) hB))

def Range.cost (h : Range e r) (φ : Cutoff Space2) (B : ℝ≥0∞) :=
  (ENNReal.ofReal (h.constant^e) * (windowMass φ e * B))^(1/e)

lemma Range.cost_limit {ι : Type*} {l : Filter ι} {b : ι → ℝ≥0∞} (h : Range e r)
    (φ : Cutoff Space2) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => h.cost φ (b i)) l (𝓝 0) := by
  have ht := (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hb (Or.inr (windowMass_lt_top φ h.pos).ne))
    (Or.inr (ENNReal.ofReal_ne_top (r:=h.constant^e)))).ennrpow_const (1/e)
  simpa only [Range.cost,mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr h.pos)] using ht

lemma Version.bound {X : Ω → H^{-r}(Space2)} (hX : Version P φ u X)
    (h : Range e r) (hu : Measurable (uncurry u)) (hB : B < ∞)
    (hb : ∀ x, (∫⁻ ω, ‖u ω x‖ₑ^e ∂P) ≤ B) :
    (∫⁻ ω, ‖X ω‖ₑ ∂P) ≤ h.cost φ B := by
  have hh := mass_le φ hu h.pos.le hb
  exact (hX.l1 h hu (hh.trans_lt (ENNReal.mul_lt_top (windowMass_lt_top φ h.pos) hB))).trans
    (ENNReal.rpow_le_rpow (mul_le_mul_right hh _) (one_div_nonneg.mpr h.pos.le))

omit [IsProbabilityMeasure P] in
lemma interpolate {g : Ω → ℝ≥0∞} (hg : Measurable g) (hl : 1 < ℓ) (he : ℓ < e)
    (hb : (∫⁻ ω, g ω ^ e ∂P) ≤ B) :
    (∫⁻ ω, g ω ^ ℓ ∂P) ≤ B ^ ((ℓ-1)/(e-1)) * (∫⁻ ω, g ω ∂P) ^ (1 - (ℓ-1)/(e-1)) := by
  let θ := (ℓ-1)/(e-1)
  have h₀ : 0 < θ := div_pos (by linarith) (by linarith)
  have h₁ : θ < 1 := (div_lt_one (by linarith : 0 < e - 1)).mpr (by linarith)
  have h := lintegral_mul_rpow_le (μ:=P) hg (hg.pow_const (e-1)) h₀ h₁
  have hx (a : ℝ≥0∞) : a * (a ^ (e-1)) ^ θ = a ^ ℓ := by
    rw [← ENNReal.rpow_mul,show (e-1)*θ = ℓ-1 by
      unfold θ; field_simp [show e - 1 ≠ 0 by linarith]]
    conv => rhs; rw [show ℓ = 1 + (ℓ-1) from by ring]
    rw [ENNReal.rpow_add_of_nonneg 1 (ℓ-1) zero_le_one (sub_nonneg.mpr hl.le),ENNReal.rpow_one]
  have hy (a : ℝ≥0∞) : a * a ^ (e-1) = a ^ e := by
    conv => rhs; rw [show e = 1+(e-1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
  simp_rw [hx,hy] at h
  exact h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hb h₀.le) _)

lemma mass_eq (φ : Cutoff Space2) (hu : Measurable (uncurry u)) (he : 0 ≤ e) :
    mass P φ u e = ∫⁻ x, ‖φ.val x‖ₑ^e * ∫⁻ ω, ‖u ω x.ofLp‖ₑ^e ∂P := by
  unfold mass
  rw [lintegral_lintegral_swap ((measurable_spatial φ hu).eNorm.pow_const e).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp_rw [enorm_spatial,ENNReal.mul_rpow_of_nonneg _ _ he]
  rw [lintegral_const_mul _ (f:=fun ω => ‖u ω x.ofLp‖ₑ^e) ((hu.comp (measurable_id.prodMk
    (measurable_const (a:=x.ofLp)))).eNorm.pow_const e)]

variable {w : ℕ → Ω → Space 2 → ℝ}

lemma point_mass_le (hl : 0 < ℓ) (he : ℓ < e) (hu : Measurable (uncurry u))
    (hb : ∀ x, (∫⁻ ω, ‖u ω x‖ₑ^e ∂P) ≤ B) (x : Space 2) :
    (∫⁻ ω, ‖u ω x‖ₑ^ℓ ∂P) ≤ B ^ (ℓ/e) := by
  have hm : Measurable (fun ω => ‖u ω x‖ₑ) :=
    (hu.comp (measurable_id.prodMk measurable_const)).eNorm
  have h := lintegral_rpow_le_rpow_lintegral_mul (μ:=P) hm hl he
  rw [measure_univ,ENNReal.one_rpow,mul_one] at h
  exact h.trans (ENNReal.rpow_le_rpow (hb x) (div_nonneg hl.le (hl.trans he).le))

lemma mass_limit (φ : Cutoff Space2) (hl : 1 < ℓ) (he : ℓ < e)
    (hw : ∀ k, Measurable (uncurry (w k))) (hB : B < ∞)
    (hb : ∀ k x, (∫⁻ ω, ‖w k ω x‖ₑ^e ∂P) ≤ B)
    (ht : ∀ x, Tendsto (fun k => ∫⁻ ω, ‖w k ω x‖ₑ ∂P) atTop (𝓝 0)) :
    Tendsto (fun k => mass P φ (w k) ℓ) atTop (𝓝 0) := by
  have hl₀ := zero_lt_one.trans hl
  have hme (k : ℕ) (x : Space2) : Measurable (fun ω => ‖w k ω x.ofLp‖ₑ) :=
    ((hw k).comp (measurable_id.prodMk measurable_const)).eNorm
  have hme' (k : ℕ) : Measurable (fun x : Space2 => ∫⁻ ω, ‖w k ω x.ofLp‖ₑ^ℓ ∂P) :=
    ((((hw k).comp (measurable_snd.prodMk
      ((WithLp.measurable_ofLp 2 (Space 2)).comp measurable_fst))).eNorm.pow_const ℓ)
       ).lintegral_prod_right'
  let G (x : Space2) := ‖φ.val x‖ₑ^ℓ
  have hm : Measurable G := φ.smooth.continuous.measurable.eNorm.pow_const _
  simp_rw [fun k => mass_eq (P:=P) φ (hw k) hl₀.le]
  rw [← lintegral_zero (μ:= (volume : Measure Space2))]
  refine tendsto_lintegral_of_dominated_convergence (fun x => G x * B^(ℓ/e))
    (fun k => hm.mul (hme' k)) (fun k => ae_of_all _ fun x =>
      mul_le_mul_right (point_mass_le hl₀ he (hw k) (hb k) _) _) ?_ (ae_of_all _ fun x => ?_)
  · rw [lintegral_mul_const _ hm]
    exact (ENNReal.mul_lt_top (windowMass_lt_top φ hl₀)
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hl₀.le (hl₀.trans he).le) hB.ne)).ne
  · let θ := (ℓ-1)/(e-1)
    have h₀ : 0 < θ := div_pos (by linarith) (by linarith)
    have h₁ : θ < 1 := (div_lt_one (by linarith : 0 < e - 1)).mpr (by linarith)
    have hG : G x ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hl₀.le (x:=‖φ.val x‖ₑ) eNorm_ne_top).ne
    have h := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      ((ht x.ofLp).ennrpow_const (1-θ))
        (Or.inr (ENNReal.rpow_lt_top_of_nonneg h₀.le hB.ne).ne)) (Or.inr hG)
    rw [ENNReal.zero_rpow_of_pos (by linarith : 0 < 1-θ),mul_zero,mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun k => mul_le_mul_right
        (interpolate (hme k x) hl he (hb k x.ofLp)) _)

lemma version_limit {Z : ℕ → Ω → H^{-r}(Space2)} (hl : Range ℓ r) (he : ℓ < e)
    (hw : ∀ k, Measurable (uncurry (w k))) (hB : B < ∞)
    (hb : ∀ k x, (∫⁻ ω, ‖w k ω x‖ₑ^e ∂P) ≤ B)
    (ht : ∀ x, Tendsto (fun k => ∫⁻ ω, ‖w k ω x‖ₑ ∂P) atTop (𝓝 0))
    (hZ : ∀ k, Version P φ (w k) (Z k)) :
    Tendsto (fun k => ∫⁻ ω, ‖Z k ω‖ₑ ∂P) atTop (𝓝 0) := by
  have h := (ENNReal.Tendsto.const_mul (mass_limit φ hl.lo he hw hB hb ht)
    (Or.inr (ENNReal.ofReal_ne_top (r:=hl.constant^ℓ)))).ennrpow_const (1/ℓ)
  rw [mul_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hl.pos)] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun k => (hZ k).l1 hl (hw k)
      ((mass_le φ (hw k) hl.pos.le (point_mass_le hl.pos he (hw k) (hb k))).trans_lt
        (ENNReal.mul_lt_top (windowMass_lt_top φ hl.pos)
          (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hl.pos.le (hl.pos.trans he).le) hB.ne))))

end Planar
end NonlinearEW.Sobolev
