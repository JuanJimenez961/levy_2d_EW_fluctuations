import NonlinearEW.PositiveObserved

/-!
# Uniform choice of the parameters

The mesh depends only on the compact subcritical range, horizon,
polynomial lower exponent and requested approximation power.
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
variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}


structure Schedule (G T D E : ℝ) where
  horizon : 0 < T
  positive : 0 < G
  slack : ℝ
  slack_pos : 0 < slack
  margin : G * exp slack < critical
  q : ℝ
  K : ℝ
  tail : Tail (buffer G slack) q K
  mesh : Mesh q (orderBase G slack (minimumCap T G)) D E

theorem choose_slack {G : ℝ} (hG : G ∈ Set.Ioo 0 critical) :
    ∃ ρ : ℝ, 0 < ρ ∧ G * exp ρ < critical := by
  have ht : Tendsto (fun x : ℝ => G * exp x) (𝓝[>] (0:ℝ)) (𝓝 G) := by
    have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h₀.rexp.const_mul G
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hG.2))).exists

theorem schedule_exists (hG : G ∈ Set.Ioo 0 critical) (hT : 0 < T)
    (hD : 0 ≤ D) (hE : 0 < E) : Nonempty (Schedule G T D E) := by
  obtain ⟨ρ,hρ,hm⟩ := choose_slack hG
  have hb := buffer_inside hG.1 hm
  obtain ⟨q,K,hk⟩ := tail_exists (show buffer G ρ ∈ Set.Ico 0 radius from ⟨hb.1.le,hb.2⟩)
  exact ⟨⟨hT,hG.1,ρ,hρ,hm,q,K,hk,⟨hk.rate,
    orderBase_ge hG.1 hm (minimumCap_one T G),hD,hE⟩⟩⟩

namespace Schedule
variable (s : Schedule G T D E)

theorem cap_eq (hβ : 0 < β) (T G : ℝ) : β*(minimumCap T G/β) = minimumCap T G :=
  mul_div_cancel₀ _ hβ.ne'

theorem ready_eventually (hc : 0 < c₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < β → c₀*τ^D ≤ κ → κ ≤ G →
      α*β^α = κ*τ^2 →
      Ready s.mesh α β κ (minimumCap T G/β) T G s.slack s.K c₀ := by
  filter_upwards [self_mem_nhdsWithin,region_eventually s.horizon s.margin,
    fixed_cap_eventually s.slack_pos (minimumCap T G),scale_small_eventually G c₀ D,
    ell_one_eventually,s.mesh.mask_small_eventually] with τ ht hr hf hs hl he
  intro α β κ hτ hβ hk hk' hz
  subst τ
  change 0 < 2-α at ht
  have hκ := (mul_pos hc (Real.rpow_pos_of_pos ht D)).trans_le hk
  have hw := hr _ _ hκ hk' (minimumCap_one T G) hf
  have ha : 0 ≤ α := by linarith [hw.small]
  have hm := s.mesh.margin_pos ht hl
  have hw' : Region κ (β*(minimumCap T G/β)) (2-α) T G s.slack := by
    rw [cap_eq hβ]
    exact hw
  exact ⟨⟨ha,sub_pos.mp ht,hβ,hκ.le,hz,hw'.cap,hm.le⟩,
    ⟨hw',s.tail,by rw [cap_eq hβ],hc,hk,hl,he⟩,(cap_eq hβ _ _).symm.le,hs⟩

def rate (s : Schedule G T D E) (c₀ : ℝ) (d : ι → Flat.Probe) (c : ι → ℝ) :=
  observationRate s.mesh G s.slack (minimumCap T G) T s.K c₀ d c

theorem rate_tendsto (c₀ : ℝ) (d : ι → Flat.Probe) (c : ι → ℝ) :
    Tendsto (s.rate c₀ d c) (𝓝[>] 0) (𝓝 0) :=
  observationRate_tendsto ..

theorem estimate (r : Ready s.mesh α β κ (minimumCap T G/β) T G s.slack s.K c₀)
    (hN : SatisfiesMecke N P (intensity 2 α)) (d : ι → Flat.Probe) (c : ι → ℝ)
    (ht : ∀ i, (d i).t ≤ T) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (observed d c N α β ω) ∂P) -
      target (Real.sqrt (variance κ * (combinedEnergy d c : ℝ))) f| ≤
      s.rate c₀ d c (2-α) := by
  have h := observed_normal r hN d c ht hf
  rw [cap_eq r.setup.beta] at h
  exact h

end Schedule

theorem variance_continuous {g : ℝ} (hg : g ∈ Set.Ioo 0 critical) : ContinuousAt variance g := by
  have hh : ContinuousAt (fun y : ℝ => y / (4*π)) g := by fun_prop
  have h₁ := subcritical hg
  have hd : ContinuousAt density (g/(4*π)) := by
    refine ((hasDerivAt_C h₁).continuousAt.div continuousAt_id h₁.1.ne').congr ?_
    filter_upwards [lt_mem_nhds h₁.1] with z hz
    exact (ite_eq_right (show z ≠ 0 from ne_of_gt hz)).symm
  exact hd.tendsto.comp hh.tendsto

end NonlinearEW.Positive
