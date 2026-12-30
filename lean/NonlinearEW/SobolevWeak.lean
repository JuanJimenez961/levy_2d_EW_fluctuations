import NonlinearEW.SobolevMild
import NonlinearEW.HilbertApproximation

/-!
# Local negative Sobolev convergence of the nonlinear flat solution

For the limit it is enough to construct spatial versions on the tail of
the sequence. The full joint field law is specified on every finite
collection of windows, including their cross-covariances.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White
open NonlinearEW.Hilbert

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Profile.Z)} [∀ n, IsSFiniteKernel (N n)]
  {T r e : ℝ} {φ : Cutoff Space2}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
include hN ha h₂ hβ h hg

omit [∀ n, IsSFiniteKernel (N n)] [∀ n, IsProbabilityMeasure (P n)] in
lemma rows_eventually (he : Range e r) (ht : 0 < T) :
    ∀ᶠ n in atTop, Row (N n) (P n) (α n) (β n) e T := by
  filter_upwards [High.admissible_eventually ha h₂ hβ h hg he.hi ht] with n hn
  exact ⟨hN n,ha n,h₂ n,hβ n,ht,he.lo,hn⟩

theorem mild_compared (hr : 0 < r) (ht : 0 < T) {X : (n : ℕ) → Ω n → H^{-r}(Space2)}
    (hX : ∀ᶠ n in atTop, Version (P n) φ (mild (N n) (α n) (β n) ht) (X n)) :
    Compared (heatInput hr φ ht) α N P X := by
  obtain ⟨ℓ,e,hℓ,he,hle⟩ := ranges hr
  intro Y hY
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (comparisonCost_limit he hr φ ht ha h₂ hβ h hg)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hX,rows_eventually hN ha h₂ hβ h hg he ht] with n hx hn
  exact hn.comparison he hℓ hle hr
    ((mild_iff (hN n) (ha n) (hβ n).le ht).mp hx) (hY n)

theorem local_mild_of_versions (hr : 0 < r) (ht : 0 < T)
    {Q : ℕ → Prop} (hq : ∀ᶠ n in atTop, Q n)
    (hv : ∀ n, Q n → ∀ j, ∃ X : Ω n → H^{-r}(Space2),
      Version (P n) (window Space2 j) (mild (N n) (α n) (β n) ht) X) :
    ∃ (X : (n : ℕ) → Ω n → Local Space2 (-r)) (ν : ProbabilityMeasure (Local Space2 (-r))),
      (∀ n, Q n → LocalVersion (P n) (mild (N n) (α n) (β n) ht) (X n)) ∧
      FamilyLaw (fun j => heatInput hr (window Space2 j) ht)
        ((ν : Measure (Local Space2 (-r))).map Subtype.val) ∧
      TendstoInDistribution X atTop id P (ν : Measure (Local Space2 (-r))) := by
  classical
  have ex (n) : ∃ X : ℕ → Ω n → H^{-r}(Space2),
      (∀ j, Measurable (X j)) ∧
      (Q n → ∀ j, Version (P n) (window Space2 j) (mild (N n) (α n) (β n) ht) (X j)) ∧
      ∀ᵐ ω ∂P n, (fun j => X j ω) ∈ localSet Space2 (-r) := by
    by_cases hn : Q n
    · choose X hX using hv n hn
      exact ⟨X,fun j => (hX j).meas,fun _ => hX,version_compatible hX⟩
    · obtain ⟨v,hv'⟩ := localSet_nonempty (E:=Space2) (-r)
      exact ⟨fun j _ => v j,fun _ => measurable_const,fun h' => (hn h').elim,
        ae_of_all _ fun _ => hv'⟩
  choose Y hm hY hc using ex
  obtain ⟨X,ν,hX,he,hν,hlim⟩ := closed_compared_limit
    (fun j => heatInput hr (window Space2 j) ht) hN ha h₂ h
    (localSet_closed _) (localSet_nonempty _) (X:=fun j n => Y n j)
    (fun j n => hm n j) (fun j => mild_compared hN ha h₂ hβ h hg hr ht
      (hq.mono fun n hn => hY n hn j)) hc
  refine ⟨X,ν,fun n hn => ⟨hX n,fun j => ?_⟩,hν,hlim⟩
  exact (hY n hn j).congr ((measurable_pi_apply j).comp
    (measurable_subtype_coe.comp (hX n))) ((he n).symm.mono fun _ h' => congrFun h' j)

/-- The EW limit with versions on the entire tail of the sequence. -/
theorem local_mild_tail (hr : 0 < r) (ht : 0 < T) :
    ∃ (X : (n : ℕ) → Ω n → Local Space2 (-r)) (ν : ProbabilityMeasure (Local Space2 (-r))),
      (∀ᶠ n in atTop, LocalVersion (P n) (mild (N n) (α n) (β n) ht) (X n)) ∧
      FamilyLaw (fun j => heatInput hr (window Space2 j) ht)
        ((ν : Measure (Local Space2 (-r))).map Subtype.val) ∧
      TendstoInDistribution X atTop id P (ν : Measure (Local Space2 (-r))) := by
  obtain ⟨_,he⟩ := (range_eventually hr).exists
  have hr₀ := rows_eventually hN ha h₂ hβ h hg he ht
  obtain ⟨X,ν,hX,hν,hlim⟩ := local_mild_of_versions hN ha h₂ hβ h hg hr ht hr₀
    (fun n hn j => by
      obtain ⟨Y,hY⟩ := hn.normalized_version he (window Space2 j)
      exact ⟨Y,(mild_iff (hN n) (ha n) (hβ n).le ht).mpr hY⟩)
  exact ⟨X,ν,hr₀.mono hX,hν,hlim⟩

end Planar
end NonlinearEW.Sobolev
