import NonlinearEW.OrderedRiemann

/-!
# One deterministic schedule for the logarithmic blocks

The local strengths decay to κτ at the last retained block. We use
the normal approximation with exponent D+1 simultaneously on all
blocks. Its mesh, the cap and all constants are independent of α, β,
the block index and the underlying probability space.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (A C U critical radius variance density ell smallScale minimumCap
  subcritical Schedule Mesh Ready Region)
variable {G D c t s b τ α β κ M : ℝ} {i j m J : ℕ}

structure Plan (G D c : ℝ) where
  range : G ∈ Ioo 0 critical
  lower : 0 < c
  exponent : 0 < D
  schedule : Schedule G 1 (D+1) 2

namespace Plan

theorem exists_plan (hG : G ∈ Ioo 0 critical) (hD : 0 < D) (hc : 0 < c) :
    Nonempty (Plan G D c) := by
  obtain ⟨s⟩ := Positive.schedule_exists hG zero_lt_one
    (show 0 ≤ D+1 by linarith) (show (0:ℝ) < 2 by norm_num)
  exact ⟨⟨hG,hc,hD,s⟩⟩

variable (p : Plan G D c)

abbrev mesh := p.schedule.mesh

lemma deep (hτ : 0 < τ) (hℓ : 1 ≤ ell τ) : smallScale τ ≤ p.mesh.margin τ / 2 := by
  have hq : 2 ≤ p.mesh.Q := by linarith [p.mesh.P_pos,p.mesh.Q_ge]
  unfold Mesh.margin
  linarith [mul_le_mul_of_nonneg_right hq (Positive.smallScale_pos hτ hℓ).le]

structure Small (τ : ℝ) : Prop where
  pos : 0 < τ
  short : τ ≤ rim 1
  log : 1 ≤ ell τ
  step : smallScale τ ≤ 1
  slack : Slack τ (p.mesh.margin τ) 1 0
  ready : ∀ α β κ : ℝ, 2-α = τ → 0 < β → c*τ^(D+1) ≤ κ → κ ≤ G →
    α*β^α = κ*τ^2 →
    Ready p.mesh α β κ (minimumCap 1 G/β) 1 G p.schedule.slack p.schedule.K c

lemma small_eventually : ∀ᶠ τ in 𝓝[>] (0:ℝ), p.Small τ := by
  have hr : 0 < rim 1 := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [Ioo_mem_nhdsGT hr,Positive.ell_one_eventually,
    Positive.smallScale_tendsto.eventually (ge_mem_nhds zero_lt_one),
    p.schedule.ready_eventually p.lower,Ioo_mem_nhdsGT (exp_pos (-|log (bufferGap 0)|))]
    with τ ht hl hs hd hg
  refine ⟨ht.1,ht.2.le,hl,hs,?_,hd⟩
  have he := log_le_log ht.1 hg.2.le
  rw [log_exp] at he
  rw [Slack,log_one,abs_zero,zero_add]
  exact (mul_le_mul_of_nonneg_left (show |log (bufferGap 0)| ≤ ell τ by
    unfold ell; linarith) ht.1.le).trans (p.deep ht.1 hl)

end Plan

variable {p : Plan G D c}

structure Run (p : Plan G D c) (α β κ : ℝ) : Prop where
  small : p.Small (2-α)
  beta : 0 < β
  power : c*(2-α)^D ≤ κ
  upper : κ ≤ G
  coupling : α*β^α = κ*(2-α)^2

namespace Run
variable (r : Run p α β κ)
include r

lemma pos : 0 < 2-α := r.small.pos
lemma one : 2-α < 1 := r.small.short.trans_lt (rim_lt 1)
lemma alpha : 1 < α := by linarith [r.one]
lemma alpha_pos : 0 < α := zero_lt_one.trans r.alpha
lemma alpha_upper : α < 2 := sub_pos.mp r.pos
lemma strength : 0 < κ :=
  (mul_pos p.lower (Real.rpow_pos_of_pos r.pos D)).trans_le r.power
lemma inside : κ ∈ Ioo 0 critical := ⟨r.strength,r.upper.trans_lt p.range.2⟩
lemma step : 2-α ≤ smallScale (2-α) := Positive.smallScale_ge r.pos.le r.small.log
lemma scale_pos : 0 < smallScale (2-α) := r.pos.trans_le r.step

theorem strip : Strip α β κ (minimumCap 1 G) (p.mesh.margin (2-α)) :=
  ⟨⟨r.alpha_pos,r.alpha_upper,r.beta,r.strength,r.coupling,zero_lt_one,
    Positive.minimumCap_one 1 G,le_rfl,(p.mesh.margin_pos r.pos r.small.log).le,r.small.slack⟩,
    r.small.short,p.deep r.pos r.small.log⟩

theorem ready :
    Ready p.mesh α β κ (minimumCap 1 G/β) 1 G p.schedule.slack p.schedule.K c := by
  refine r.small.ready α β κ rfl r.beta ?_ r.upper r.coupling
  rw [Real.rpow_add r.pos,Real.rpow_one,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_pos p.lower (Real.rpow_pos_of_pos r.pos D)).le
    r.one.le).trans r.power

theorem region : Region κ (minimumCap 1 G) (2-α) 1 G p.schedule.slack := by
  have hr := r.ready.tuned.region
  rw [Schedule.cap_eq r.beta] at hr
  exact hr

theorem admissible : AdmissibleData α β (globalCap β (minimumCap 1 G) 1) 1 1 κ G := by
  refine admissible_of_region (ρ:=p.schedule.slack) ?_ r.beta ?_ zero_lt_one le_rfl r.coupling
  · rw [globalCap_scale r.beta,one_mul]
    exact r.region
  rw [globalCap_scale r.beta,one_mul]

theorem local_ready (hj : j < length (2-α)) :
    Ready p.mesh α (localCoupling α β (scaleAt 1 0 j)) (localLambda α κ (scaleAt 1 0 j))
      (minimumCap 1 G/localCoupling α β (scaleAt 1 0 j)) 1 G p.schedule.slack p.schedule.K c := by
  have ha := scaleAt_pos zero_lt_one 0 j
  refine r.small.ready _ _ _ rfl (localCoupling_pos α r.beta ha) ?_ ?_
    (localCoupling_scale r.alpha_pos r.beta r.coupling ha)
  · rw [attenuate_local]
    exact attenuate_floor p.lower r.pos r.power hj
  rw [attenuate_local]
  exact (attenuate_le r.strength.le r.pos.le j).trans r.upper

end Run
end Rate
end NonlinearEW.Ordered
