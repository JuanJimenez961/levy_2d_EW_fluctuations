import NonlinearEW.MarkProjection

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Profile
variable (m : Profile)


variable {q : SpaceTime 2}

theorem step_ui (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (h2 : α<2) (hβ : 0≤β) (hq : 0≤q.1) :
    UniformIntegrable (m.step N α β q) 1 P := by
  let g := seqSolReal N α β invLevel q
  have hd : (↑(2 : ℕ) : ℝ) * (α - 1) / 2 < 1 := by norm_num; linarith
  have hui : UnifIntegrable g 1 P :=
    (uniformIntegrable_seqSolReal hN hα h2 hd hβ invLevel_pos invLevel_anti hq).unifIntegrable
  have copies (k : ℕ) : UnifIntegrable ((k+1) • g) 1 P := by
    induction k with
    | zero => simpa using hui
    | succ k ih => rw [succ_nsmul]; exact ih.add hui
  obtain ⟨j,hj⟩ := exists_nat_gt m.size
  refine ⟨(copies j).ae_mono (fun k => (m.step_int hN hα hβ hq k).aestronglyMeasurable) ?_,
    m.step_bound hN hα hβ hq⟩
  intro k
  filter_upwards [ae_seqSol_lt_top hN hα hβ invLevel_pos hq k] with ω hω
  have h := m.sol_dom (weightTop β (invLevel k)) (massTop α β (invLevel k)) (N ω) q hq
  have hreal : m.step N α β q k ω ≤ m.size * g k ω := by
    have hb : ENNReal.ofReal m.size * seqSol N α β invLevel q k ω ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.ne
    have he := ENNReal.toReal_mono hb h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal m.nn] at he
    exact he
  have hg : 0 ≤ g k ω := ENNReal.toReal_nonneg
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.eNorm_eq_ofReal (show 0 ≤ m.step N α β q k ω from ENNReal.toReal_nonneg),
    Real.eNorm_eq_ofReal (show 0 ≤ (↑j+1)*g k ω by positivity)]
  exact ENNReal.ofReal_le_ofReal (hreal.trans (mul_le_mul_of_nonneg_right (by linarith) hg))

/-- Jointly measurable version using the deterministic inverse levels. -/
def full (N : Kernel Ω (Atom (Space 2))) (α β : ℝ) (q : SpaceTime 2) (ω : Ω) : ℝ :=
  liminf (fun k => m.step N α β q k ω) atTop

theorem full_meas : Measurable fun r : SpaceTime 2 × Ω => m.full N α β r.1 r.2 :=
  Measurable.liminf (fun k =>
    (m.top_meas (α:=α) (β:=β) (a:=invLevel k) (N:=N)).ennreal_toReal)

theorem full_at (q : SpaceTime 2) : Measurable (m.full N α β q) := by
  have h := (m.full_meas (N:=N) (α:=α) (β:=β)).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  exact h

theorem full_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) :
    m.full N α β q =ᵐ[P] (marks N).limitProcess (m.step N α β q) P := by
  filter_upwards [(m.martingale hN hα hβ hq).submartingale.ae_tendsto_limitProcess
    (m.step_bound hN hα hβ hq)] with ω hω
  exact hω.liminf_eq

theorem full_l1 (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (h2 : α<2) (hβ : 0≤β) (hq : 0≤q.1) :
    Tendsto (fun k => ∫⁻ ω, ‖m.step N α β q k ω - m.full N α β q ω‖ₑ ∂P)
      atTop (𝓝 0) := by
  have ht := (m.martingale hN hα hβ hq).submartingale.tendsto_eLpNorm_one_limitProcess
    (m.step_ui hN hα h2 hβ hq)
  refine ht.congr (fun k => ?_)
  let X := m.step N α β q k
  rw [eLpNorm_congr_ae ((Filter.EventuallyEq.rfl (f:=X)).sub (m.full_ae hN hα hβ hq).symm),
    eLpNorm_one_eq_lintegral_eNorm ((m.step_int hN hα hβ hq k).aestronglyMeasurable.sub
      (m.full_at q).aestronglyMeasurable)]
  rfl


theorem step_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) :
    ∀ᵐ ω ∂P, Tendsto (fun k => m.step N α β q k ω) atTop (𝓝 (m.full N α β q ω)) := by
  filter_upwards [(m.martingale hN hα hβ hq).submartingale.ae_tendsto_limitProcess
    (m.step_bound hN hα hβ hq)] with ω hω
  unfold full
  rw [hω.liminf_eq]
  exact hω

/-- Coincidence with Juan Jimenez's flat solution, on the same noise. -/
theorem flat_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) :
    flat.full N α β q =ᵐ[P] solLimit N α β P q := by
  filter_upwards [ae_tendsto_seqLimit hN hα hβ invLevel_pos invLevel_anti hq]
    with ω hω
  exact hω.liminf_eq

theorem step_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) (j : ℕ) :
    ∫ ω, m.step N α β q j ω ∂P = m.real q := by
  have ha := integral_toReal (m.top_at (N:=N) (α:=α) (β:=β) (a:=invLevel j) q).aemeasurable
    (top_finite m hN hα hβ (invLevel_pos j) q hq)
  rw [top_mean m hN hα hβ (invLevel_pos j) q hq] at ha
  exact ha

theorem full_int (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (hq : 0≤q.1) : Integrable (m.full N α β q) P :=
  (memLp_one_iff_integrable.mp (Filtration.memLp_limitProcess_of_eLpNorm_bdd
    (𝓕 := marks N) (fun k => (m.step_int hN hα hβ hq k).aestronglyMeasurable)
    (m.step_bound hN hα hβ hq))).congr (m.full_ae hN hα hβ hq).symm

theorem full_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (h2 : α<2) (hβ : 0≤β) (hq : 0≤q.1) :
    ∫ ω, m.full N α β q ω ∂P = m.real q := by
  have h := tendsto_integral_of_L1 _ (m.full_at q).aestronglyMeasurable
    (Eventually.of_forall (m.step_int hN hα hβ hq)) (m.full_l1 hN hα h2 hβ hq)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun k =>
    (m.step_mean hN hα hβ hq k).symm))

theorem full_enorm (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (h2 : α<2) (hβ : 0≤β) (hq : 0≤q.1) :
    ∫⁻ ω, ‖m.full N α β q ω‖ₑ ∂P = m.val q := by
  have hnn : 0 ≤ᵐ[P] m.full N α β q := by
    filter_upwards [m.step_ae hN hα hβ hq] with ω hω
    exact ge_of_tendsto' hω fun _ => ENNReal.toReal_nonneg
  have h := ofReal_integral_eq_lintegral_ofReal (m.full_int hN hα hβ hq) hnn
  rw [m.full_mean hN hα h2 hβ hq, real, ENNReal.ofReal_toReal (m.finite q hq)] at h
  refine Eq.trans (lintegral_congr_ae ?_) h.symm
  filter_upwards [hnn] with ω hω
  exact Real.eNorm_eq_ofReal hω

theorem step_error_le (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h2 : α<2) (hβ : 0≤β) (hq : 0≤q.1) (k : ℕ) :
    ∫⁻ ω, ‖m.step N α β q k ω - m.full N α β q ω‖ₑ ∂P ≤
      ENNReal.ofReal m.size + ENNReal.ofReal m.size := by
  refine (lintegral_mono (fun ω => eNorm_sub_le)).trans ?_
  rw [lintegral_add_right _ (m.full_at (N:=N) (α:=α) (β:=β) q).eNorm, m.full_enorm hN hα h2 hβ hq]
  refine add_le_add (le_trans ?_ (m.bound q hq)) (m.bound q hq)
  rw [← top_mean m hN hα hβ (invLevel_pos k) q hq]
  apply lintegral_mono
  intro ω
  dsimp only [step]
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

end Profile
end White
end NonlinearEW
