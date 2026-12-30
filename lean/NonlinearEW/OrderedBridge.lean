import NonlinearEW.OrderedTestLimit

/-!
# Construction of the transition density on the original Poisson space

The point-source kernel has a uniform moment of some order above α
on every bounded mark band. Deletion of the large marks therefore
proves uniform integrability of its nonnegative mark martingale.
The same deterministic inverse levels define all endpoint versions.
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
variable {p : ℝ} {y : Fin 2 → ℝ}

def kernel (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β s : ℝ) (y : Fin 2 → ℝ) :=
  full N α β s (kprof heat s y)

def ratio (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β s : ℝ)
    (y : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)) (ω : Ω) :=
  kernel N α β s y q ω / (heat (q.1-s) q.2 y).toReal

lemma kernel_meas (s : ℝ) (y : Fin 2 → ℝ) :
    Measurable (uncurry (kernel N α β s y)) :=
  measurable_full (isHarmonic_heat s y).measurable

lemma kernel_meas_at (s : ℝ) (y : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)) :
    Measurable (kernel N α β s y q) :=
  Measurable.liminf fun k => (measurable_upper (N:=N) (α:=α) (β:=β) (s:=s)
    (a:=invLevel k) (isHarmonic_heat s y).measurable q).ennreal_toReal

def bandMomentRate (α β p L : ℝ) :=
  momentRate 2 (p-1) (4 * (α * β ^ p * L ^ (p-α) / (p-α)))

theorem bridge_band_moment (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (y : Fin 2 → ℝ) (hq : s ≤ q.1) :
    (∫⁻ ω, cutoffKernel α β b L (N ω) s y q ^ p ∂P) ≤
      ENNReal.ofReal (2 * Real.exp (bandMomentRate α β p L * (q.1-s))) *
      heat (q.1-s) q.2 y ^ p := by
  have hd : ((2:ℕ):ℝ)*(p-1)/2 < 1 := by norm_num; linarith
  have hK : 0 ≤ α * β ^ p * L ^ (p-α) / (p-α) :=
    div_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans ha).le (Real.rpow_nonneg hβ _))
      (Real.rpow_nonneg (hb.trans_le hL).le _)) (sub_nonneg.mpr hp.le)
  have h := lintegral_solK_heat_rpow_le (meckeAfter_of_satisfiesMecke hN s)
    (measurable_weight β b L) (mass_nonneg ha hβ hb hL) (lintegral_weight ha hβ hb hL)
    (θ:=p-1) (by linarith) (by linarith) hd hK
    (by rw [show 1+(p-1)=p by ring]
        exact lintegral_weight_rpow_le (zero_lt_one.trans ha).le hβ hb.le hp) y q hq
  simp only [show 1+(p-1)=p by ring,measure_univ,one_mul] at h
  exact h

lemma high_tail_zero (ha : 1 < α) (β s t : ℝ) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    Tendsto (fun L => 2 * ENNReal.ofReal (massTop α β L * (t-s)) * r) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr ha)
  rw [neg_sub] at h
  have h' := ENNReal.tendsto_ofReal ((h.const_mul (α*β/(α-1))).mul_const (t-s))
  simp only [mul_zero,zero_mul,ENNReal.ofReal_zero] at h'
  have hi := ENNReal.Tendsto.const_mul h' (a:=2) (Or.inr ENNReal.ofNat_ne_top)
  simpa only [massTop,mul_zero,zero_mul] using ENNReal.Tendsto.mul_const hi (Or.inr hr)

theorem kernel_ui (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (y : Fin 2 → ℝ) (hq : s ≤ q.1) :
    UniformIntegrable (upperStep N α β s (kprof heat s y) q) 1 P := by
  have hg : IsHarmonic heat volume s (kprof heat s y) := isHarmonic_heat s y
  have hf : kprof heat s y q ≠ ∞ := ENNReal.ofReal_ne_top
  have h₀ : ∀ n, Integrable (upperStep N α β s (kprof heat s y) q n) P :=
    upper_integrable hN hg ha hβ hq hf
  have hi : ⨆ n, eLpNorm (upperStep N α β s (kprof heat s y) q n) 1 P < ∞ := by
    apply lt_of_le_of_lt (iSup_le fun k => ?_) hf.lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm (h₀ k).aestronglyMeasurable]
    exact upperStep_first hN hg ha hβ hq k
  refine ⟨unifIntegrable_of_approx fun ε hε => ?_,hi⟩
  obtain ⟨L,hL,hε'⟩ := ((eventually_ge_atTop (invLevel 0)).and
    ((high_tail_zero ha β s q.1 hf).eventually_lt_const hε)).exists
  have hl (k) : invLevel k ≤ L := (antitone_nat_of_succ_le invLevel_anti (Nat.zero_le k)).trans hL
  let U := fun k ω => cutoffKernel α β (invLevel k) L (N ω) s y q
  have hm (k) : Measurable (U k) :=
    (measurable_cutoffKernel (N:=N) s y).comp (measurable_const.prodMk measurable_id)
  let p := (α+2)/2
  have hp : α < p := by unfold p; linarith
  have hp2 : p < 2 := by unfold p; linarith
  have hr : heat (q.1-s) q.2 y ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans (ha.trans hp)).le hf
  refine ⟨fun k ω => (U k ω).toReal,?_,fun k => ?_⟩
  · exact (uniformIntegrable_toReal_of_lintegral_rpow_le hm (ha.trans hp)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr) (fun k =>
        bridge_band_moment hN ha hβ (invLevel_pos k) (hl k) hp hp2 y hq)).unifIntegrable
  · rw [eLpNorm_one_eq_lintegral_eNorm ((h₀ k).aestronglyMeasurable.sub
      (hm k).ennreal_toReal.aestronglyMeasurable)]
    exact (high_tail hN hg ha hβ (invLevel_pos k) (hl k) hq hf).trans hε'.le

theorem kernel_tendsto (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (y : Fin 2 → ℝ) (hq : s ≤ q.1) :
    Tendsto (fun k => eLpNorm
      (upperStep N α β s (kprof heat s y) q k - kernel N α β s y q) 1 P) atTop (𝓝 0) := by
  have hg : IsHarmonic heat volume s (kprof heat s y) := isHarmonic_heat s y
  have hf : kprof heat s y q ≠ ∞ := ENNReal.ofReal_ne_top
  have hm := (upper_martingale hN hg ha hβ hq hf).submartingale
  have ht := hm.tendsto_eLpNorm_one_limitProcess (kernel_ui hN ha ha' hβ y hq)
  have he : (marks N).limitProcess (upperStep N α β s (kprof heat s y) q) P =ᵐ[P]
      kernel N α β s y q := by
    filter_upwards [hm.ae_tendsto_limitProcess (kernel_ui hN ha ha' hβ y hq).2] with ω hw
    exact hw.liminf_eq.symm
  exact ht.congr (fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub he))

theorem kernel_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (y : Fin 2 → ℝ) (hq : s ≤ q.1) :
    (∫ ω, kernel N α β s y q ω ∂P) = (heat (q.1-s) q.2 y).toReal := by
  have hg : IsHarmonic heat volume s (kprof heat s y) := isHarmonic_heat s y
  have hf : kprof heat s y q ≠ ∞ := ENNReal.ofReal_ne_top
  have hi := upper_integrable hN hg ha hβ hq hf
  have ht := tendsto_integral_of_L1' _ (Eventually.of_forall hi) (kernel_tendsto hN ha ha' hβ y hq)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun k => ?_))
  have hu := upper_mean hN hg ha hβ (invLevel_pos k) hq
  exact (integral_toReal (measurable_upper hg.measurable q).aemeasurable
    (ae_lt_top (measurable_upper hg.measurable q) (hu.trans_ne hf))).symm ▸ congrArg ENNReal.toReal hu.symm

end NonlinearEW.Ordered
