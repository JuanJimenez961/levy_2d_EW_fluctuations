import NonlinearEW.ThresholdSupport

/-! Subsequence arguments for the coupling parameter and the limiting variance. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Threshold
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator


variable {s : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℝ} {D : Flat.Probe}

/-- The parameter has limsup strictly below the critical value. This definition
also excludes unbounded sequences without any boundedness hypothesis. -/
def below (s : ℕ → ℝ) := ∃ G : ℝ, G < critical ∧ ∀ᶠ n in atTop, s n ≤ G

/-- The parameter has liminf at least the critical value. -/
def above (s : ℕ → ℝ) :=
  ∀ v ∈ Ioo 0 critical, ∀ᶠ n in atTop, v ≤ s n

lemma high_subseq (h : ¬ below s) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ above (s ∘ φ) := by
  obtain ⟨v,_,hv,ht⟩ := exists_seq_strictMono_tendsto' critical_pos
  have he (n : ℕ) : ∃ m, n ≤ m ∧ v n < s m := by
    have hne : ∃ᶠ m in atTop, v n < s m := by
      by_contra hn
      exact h ⟨v n,(hv n).2,by simpa only [not_lt] using not_frequently.mp hn⟩
    exact frequently_atTop.mp hne n
  choose φ hφ h' using he
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,fun u hu => ?_⟩
  filter_upwards [ht.eventually_const_lt hu.2] with n hn
  exact (hn.trans (h' n)).le

def sublimits (D : Flat.Probe) (s : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure ℝ) :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ r ∈ Ico 0 critical,
    Tendsto (s ∘ φ) atTop (𝓝 r) → Tendsto (μ ∘ φ) atTop (𝓝 (target D r))

lemma tight_below (hs : ∀ n, 0 ≤ s n) (hl : sublimits D s μ) (hb : below s) :
    IsTightMeasureSet (laws μ) := by
  obtain ⟨G,hG,he⟩ := hb
  apply tight_subseq
  intro φ hφ
  have he' : ∀ᶠ n in atTop, (s ∘ φ) n ∈ Icc 0 G := by
    filter_upwards [hφ.eventually he] with n hn using ⟨hs _,hn⟩
  obtain ⟨r,hr,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq' he'.frequently
  exact ⟨ψ,hψ,_,hl (φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) r ⟨hr.1,hr.2.trans_lt hG⟩ ht⟩

lemma parameter_unique (hv : 0 < Sharp.variance D) (hs : ∀ n, 0 ≤ s n)
    (hl : sublimits D s μ) (hb : below s) {r : ℝ} (hr : r ∈ Ico 0 critical)
    (h : Tendsto μ atTop (𝓝 (target D r))) :
    Tendsto s atTop (𝓝 r) := by
  obtain ⟨G,hG,he⟩ := hb
  by_contra hn
  obtain ⟨U,hU,hU'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hU'
  have he' : ∀ᶠ n in atTop, (s ∘ φ) n ∈ Icc 0 G := by
    filter_upwards [hφ.tendsto_atTop.eventually he] with n hn using ⟨hs _,hn⟩
  obtain ⟨z,hz,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq' he'.frequently
  have hφψ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hz' : z ∈ Ico 0 critical := ⟨hz.1,hz.2.trans_lt hG⟩
  have hzr := target_inj D hv hz' hr
    (tendsto_nhds_unique (hl (φ ∘ ψ) hφψ z hz' ht) (h.comp hφψ))
  subst z
  obtain ⟨n,hn'⟩ := (ht.eventually (eventually_mem_set.mpr hU)).exists
  exact hp (ψ n) hn'

end NonlinearEW.Threshold
