import NonlinearEW.SobolevTop

/-!
# Passing to the limit with only a localized first moment

Convergence in mean of the densities yields a single subsequence along
which the Fourier transforms converge almost surely. A finite lower
limit of the Sobolev norms along that subsequence then suffices.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White
open NonlinearEW.Hilbert

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β T e r ℓ : ℝ}
  {φ : Cutoff Space2}
  {u : Ω → Space 2 → ℝ} {v : ℕ → Ω → Space 2 → ℝ}

lemma fft_limit {f : Space2 → ℂ} {g : ℕ → Space2 → ℂ}
    (hf : Integrable f) (hg : ∀ k, Integrable (g k))
    (h : Tendsto (fun k => ∫ x, ‖g k x - f x‖) atTop (𝓝 0)) (z : Space2) :
    Tendsto (fun k => 𝓕 (g k) z) atTop (𝓝 (𝓕 f z)) := by
  let a := fun x => Complex.exp ((↑(-2 * Real.pi * ⟪x,z⟫) * Complex.I))
  have ha : Measurable a := by unfold a; fun_prop
  have hb (x) : ‖a x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hi {b : Space2 → ℂ} (h' : Integrable b) : Integrable (fun x => a x • b x) :=
    h'.bdd_mul ha.aestronglyMeasurable (ae_of_all _ fun x => (hb x).le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun k => ?_)
  have he : 𝓕 (g k) z - 𝓕 f z = 𝓕 (fun x => g k x - f x) z := by
    rw [Real.fourier_eq',Real.fourier_eq',Real.fourier_eq',← integral_sub (hi (hg k)) (hi hf)]
    simp only [smul_sub,a]
  dsimp only
  rw [he]
  exact Real.norm_fourier_le_integral_norm _ _

lemma represents_of_liminf {f : Space2 → ℂ} {g : ℕ → Space2 → ℂ}
    {X : ℕ → H^{-r}(Space2)} (hf : Integrable f)
    (hg : ∀ k, Represents (g k) (X k))
    (h : Tendsto (fun k => ∫ x, ‖g k x - f x‖) atTop (𝓝 0))
    (hl : liminf (fun k => ‖X k‖ₑ) atTop < ∞) :
    ∃ v : H^{-r}(Space2), Represents f v := by
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hl.ne
  have hi := weighted_fatou hg (fft_limit hf (fun k => (hg k).int) h)
  have hm' : (∫⁻ z, ENNReal.ofReal (‖weighted r f z‖^2)) ≤ ENNReal.ofReal ((m:ℝ)^2) := by
    refine hi.trans (liminf_le_of_frequently_le'
      ((frequently_lt_of_liminf_lt (h:=hm)).mono fun k hk => ?_))
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
      ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact pow_le_pow_left₀ bot_le hk.le 2
  obtain ⟨v,hv,_⟩ := represents_bounded (Nat.cast_nonneg m) hf hm'
  exact ⟨v,hv⟩

omit [IsProbabilityMeasure P] in
lemma density_subseq (hu : Measurable (uncurry u)) (hv : ∀ k, Measurable (uncurry (v k)))
    (h : Tendsto (fun k => mass P φ (fun ω x => v k ω x - u ω x) 1) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k => ∫ x, ‖spatial φ (v (n k) ω) x - spatial φ (u ω) x‖) atTop (𝓝 0) := by
  let D := fun k ω x => spatial φ (v k ω) x - spatial φ (u ω) x
  let d := fun k ω => ∫ x, ‖D k ω x‖
  have hm (k) : Measurable (d k) :=
    ((measurable_spatial φ (hv k)).sub (measurable_spatial φ hu)).norm.stronglyMeasurable.integral_prod_right'.measurable
  have he (k ω x) : D k ω x = spatial φ (fun y => v k ω y - u ω y) x := by
    simp [D,spatial,mul_sub]
  have ht : TendstoInMeasure P d atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) fun k => ?_
    change eLpNorm (d k - 0) 1 P ≤ _
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hm k).aestronglyMeasurable]
    refine lintegral_mono fun ω => ?_
    apply (eNorm_integral_le_lintegral_eNorm (fun x => ‖D k ω x‖)).trans
    simp only [eNorm_norm,he,ENNReal.rpow_one]
    exact le_rfl
  exact ht.exists_seq_tendsto_ae

omit [IsProbabilityMeasure P] in
lemma version_fatou (hu : Measurable (uncurry u)) (hi : ∀ᵐ ω ∂P, Integrable (spatial φ (u ω)))
    (hv : ∀ k, Measurable (uncurry (v k))) {X : ℕ → Ω → H^{-r}(Space2)}
    (hX : ∀ k, Version P φ (v k) (X k))
    (h : Tendsto (fun k => mass P φ (fun ω x => v k ω x - u ω x) 1) atTop (𝓝 0))
    (hl : ∀ n : ℕ → ℕ, StrictMono n →
      ∀ᵐ ω ∂P, liminf (fun k => ‖X (n k) ω‖ₑ) atTop < ∞) :
    ∃ Y : Ω → H^{-r}(Space2), Version P φ u Y := by
  obtain ⟨n,hn,ht⟩ := density_subseq hu hv h
  refine version_of_ae hu ?_
  filter_upwards [ht,hl n hn,hi,ae_all_iff.mpr (fun k => (hX (n k)).rep)] with ω h₁ h₂ h₃ h₄
  exact represents_of_liminf h₃ h₄ h₁ h₂

end Planar
end NonlinearEW.Sobolev
