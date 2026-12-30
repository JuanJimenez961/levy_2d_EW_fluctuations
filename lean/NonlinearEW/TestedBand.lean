import NonlinearEW.TestedFubini

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Profile
variable (m : Profile)


def residual (α β a : ℝ) (r : SpaceTime 2) (n : Env) :=
  profileVersion α (weight β a (cutHeight β)) 0 m.val
    (mass α β a (cutHeight β)) r n - m.real r

theorem residual_meas (α β a : ℝ) : Measurable (uncurry (m.residual α β a)) :=
  (measurable_profileVersion α (measurable_weight _ _ _) _ _ m.heatFlow.measurable).sub
    (m.real_meas.comp measurable_fst)

theorem residual_pred (α β a : ℝ) (r : SpaceTime 2) (z : Z) (n : Env)
    (hr : r.1 ≤ z.1) : m.residual α β a r (n+Measure.dirac z) = m.residual α β a r n := by
  simp only [residual,profileVersion_add_dirac _ _ _ _ _ r z n hr]

omit [IsSFiniteKernel N] in
theorem residual_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (β a : ℝ) (r : SpaceTime 2) :
    ∀ᵐ ω ∂P, m.residual α β a r (N ω) =
      (m.band α β a (N ω) r).toReal - m.real r := by
  filter_upwards [ae_finitize_eq hN] with ω hω
  simp only [residual,profileVersion,hω,band]

theorem residual_mass (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (r : SpaceTime 2) (hr : 0≤r.1) :
    ∫⁻ ω, ‖m.residual α β a r (N ω)‖ₑ ∂P ≤
      ENNReal.ofReal m.size + ENNReal.ofReal m.size := by
  calc
    _ ≤ ∫⁻ ω, m.band α β a (N ω) r + m.val r ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [m.residual_ae hN β a r] with ω hω
      rw [hω]
      apply eNorm_sub_le.trans
      simp only [real, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const,measure_univ,mul_one,
        band_mean m hN hα hβ ha ha1 r hr]
      exact add_le_add (m.bound r hr) (m.bound r hr)

def remainder (α β a : ℝ) (q : SpaceTime 2) (n : Env) :=
  (m.band α β a n q).toReal - m.real q - m.first α (weight β a (cutHeight β)) n q

theorem remainder_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (q : SpaceTime 2) (hq : 0≤q.1) :
    ∀ᵐ ω ∂P, m.remainder α β a q (N ω) =
      compInt (fieldLink (weight β a (cutHeight β)) 0 q (m.residual α β a))
        (intensity 2 α) (N ω) := by
  let w := weight β a (cutHeight β)
  let U := profileVersion α w 0 m.val (mass α β a (cutHeight β))
  let J := fieldLink w 0 q U
  let J₀ := m.firstLink w q
  have hw : Measurable w := measurable_weight β a (cutHeight β)
  have hmr := mass_nonneg hα hβ ha ha1
  have hml := lintegral_weight hα hβ ha ha1
  have hU : Measurable (uncurry U) := measurable_profileVersion α hw _ _ m.heatFlow.measurable
  have hJ : Measurable (uncurry J) := measurable_fieldLink hw 0 q hU
  have hpJ : IsPredictableFun J := isPredictableFun_fieldLink _ _ _
    (profileVersion_add_dirac _ _ _ _ _)
  have h₁ := lintegral_fieldLink_profile_ne_top hN hw m.heatFlow hmr hml q (m.finite q hq)
  have h₀ := first_int (P:=P) (N:=N) m hw hml q hq
  have hdiff : fieldLink w 0 q (m.residual α β a) = fun z n => J z n - J₀ z n := by
    funext z n
    simp only [J,J₀,firstLink,residual,U,w,fieldLink,mul_sub]
  have he := ae_compInt_profile hN hw m.heatFlow hmr hml q hq (m.finite q hq)
  have ha₁ := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hJ (by simp) hpJ h₁
  have ha₀ := ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) (first_meas m hw q)
    (by simp) (first_pred m w q) h₀
  filter_upwards [he,ha₁,ha₀] with ω h ha1' ha0'
  rw [hdiff,compInt_sub ha1'.1 ha0'.1 ha1'.2 ha0'.2]
  dsimp only [J]
  rw [h]
  rfl


variable {h : Space 2 → ℝ} {H : ℝ}

theorem field_meas (T α : ℝ) (N : Kernel Ω Z) [IsSFiniteKernel N]
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {F : SpaceTime 2 → Env → ℝ}
    (hF : Measurable (uncurry F)) :
    Measurable (fun v : Space 2 × Ω =>
      compInt (fieldLink w 0 (T,v.1) F) (intensity 2 α) (N v.2)) := by
  let J := fun (v : Space 2 × Ω) (z : Z) => fieldLink w 0 (T,v.1) F z (N v.2)
  have hm : Measurable (uncurry J) := by
    have hl := (measurable_link heat _ 0 measurable_heat hw).comp
      (show Measurable (fun p : (Space 2 × Ω) × Z => ((T,p.1.1),p.2)) by fun_prop)
    have he := hF.comp
      (show Measurable (fun p : (Space 2 × Ω) × Z => ((p.2.1,p.2.2.1),N p.1.2)) by fun_prop)
    exact hl.ennreal_toReal.mul he
  have h₁ := hm.stronglyMeasurable.integral_kernel_prod_right
    (κ:=N.comap Prod.snd measurable_snd) (f:=J)
  have h₂ := hm.stronglyMeasurable.integral_prod_right' (ν:=intensity 2 α)
  exact h₁.measurable.sub h₂.measurable

theorem remainder_meas (T α β a : ℝ) (N : Kernel Ω Z) [IsSFiniteKernel N] :
    Measurable (fun v : Space 2 × Ω => m.remainder α β a (T,v.1) (N v.2)) := by
  have hm := (m.band_meas (N:=N) (α:=α) (β:=β) (a:=a)).ennreal_toReal.comp
    (show Measurable (fun v : Space 2 × Ω => ((T,v.1),v.2)) by fun_prop)
  have hr := m.real_meas.comp (show Measurable (fun v : Space 2 × Ω => (T,v.1)) by fun_prop)
  exact (hm.sub hr).sub (field_meas T α N (measurable_weight β a (cutHeight β))
    (F:=fun r _ => m.real r) (m.real_meas.comp measurable_fst))

theorem tested_remainder_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H) (ht : 0<T) :
    ∀ᵐ ω ∂P, Integrable (fun x => h x * m.remainder α β a (T,x) (N ω)) ∧
      ∫ x, h x * m.remainder α β a (T,x) (N ω) =
       compInt (testedLink (weight β a (cutHeight β)) h T (m.residual α β a))
         (intensity 2 α) (N ω) := by
  have hw := measurable_weight β a (cutHeight β)
  have hm := (lintegral_weight hα hβ ha ha1).trans_ne ENNReal.ofReal_ne_top
  have he := tested_fubini hN hw hm hh hi hH (m.residual_meas α β a)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
    (m.residual_pred α β a) (T:=T)
    (fun r hr _ => m.residual_mass hN hα hβ ha ha1 r hr)
  have ha₁ := (Measure.ae_ae_comm (μ:=volume) (ν:=P) (p:=fun x ω =>
    m.remainder α β a (T,x) (N ω) = compInt (fieldLink (weight β a (cutHeight β))
      0 (T,x) (m.residual α β a)) (intensity 2 α) (N ω))
    (measurableSet_eq_fun (m.remainder_meas T α β a N)
      (field_meas T α N hw (m.residual_meas α β a)))).mp
      (ae_of_all _ fun x => m.remainder_eq hN hα hβ ha ha1 (T,x) ht.le)
  filter_upwards [he,ha₁] with ω hω hhω
  have heq := hhω.mono (fun x hx => congrArg (h x * ·) hx)
  exact ⟨hω.1.congr (Filter.EventuallyEq.symm heq), (integral_congr_ae heq).trans hω.2⟩


def testAmount (M H L α β p T : ℝ) :=
  4 * (α * β^p * (cutHeight β)^(p-α) / (p-α)) *
    (T * (L * (1+H)) * (cost α β p T * (4 * M^p)))

def testResidual (h : Space 2 → ℝ) (T α β a : ℝ) (N : Kernel Ω Z) (ω : Ω) :=
  ∫ x, h x * m.remainder α β a (T,x) (N ω)

theorem testResidual_meas (T α β a : ℝ) (N : Kernel Ω Z) [IsSFiniteKernel N]
    (hh : Measurable h) : Measurable (m.testResidual h T α β a N) :=
  ((hh.comp measurable_fst).mul (m.remainder_meas T α β a N)).stronglyMeasurable.integral_prod_left'.measurable

/-- Testing saves a full factor 2-α in the pth power of the nonlinear part. -/
theorem tested_power (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hh : Measurable h) (hi : Integrable h) (hH : ∀ x, ‖h x‖ ≤ H) (ht : 0<T)
    (hp : α<p) (hp₂ : p<2) (hc : cost α β p T ≤ 1/4) :
    (∫⁻ ω, ‖m.testResidual h T α β a N ω‖ₑ^p ∂P) ≤
      ENNReal.ofReal (testAmount m.size H (∫ x, ‖h x‖) α β p T) := by
  have hw := measurable_weight β a (cutHeight β)
  have hm := (lintegral_weight hα hβ ha ha1).trans_ne ENNReal.ofReal_ne_top
  have hv := tested_int (T:=T) hw hm hh hi hH (m.residual_meas α β a)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
    (fun r hr _ => m.residual_mass hN hα hβ ha ha1 r hr)
  have hp1 := hα.trans hp
  have he := compInt_uniform (meckeOn_of_satisfiesMecke hN univ)
    (tested_meas hw hh (m.residual_meas α β a) T)
    (tested_pred _ _ _ (m.residual_pred α β a)) hv hp1 hp₂
  have hmom := tested_energy (P:=P) (N:=N) (α:=α) (T:=T)
    (B:=ENNReal.ofReal (cost α β p T) * (4 * (ENNReal.ofReal m.size)^p)) hw hh hi hH
    (m.residual_meas α β a) hp1.le hp₂.le (by finiteness)
    (fun r hr hrT => by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_))
        (centered_power m hN hα hβ ha ha1 hp hp₂ hc r hr hrT)
      filter_upwards [m.residual_ae hN β a r] with ω hω
      rw [hω])
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (he.trans ((mul_le_mul' le_rfl hmom).trans ?_))
  · filter_upwards [m.tested_remainder_eq hN hα hβ ha ha1 hh hi hH ht] with ω hω
    rw [testResidual,hω.2]
  · have hp₀ := zero_lt_one.trans hp1
    have hα₀ := zero_lt_one.trans hα
    have hK : 0≤ α*β^p*(cutHeight β)^(p-α)/(p-α) := by positivity [height_pos β, sub_pos.mpr hp]
    have hH₀ := (norm_nonneg _).trans (hH 0)
    have hm₀ := m.nn
    have hL : 0 ≤ ∫ x, ‖h x‖ := integral_nonneg (fun _ => norm_nonneg _)
    have hc₀ := cost_nn hα hβ hp hp₂ ht.le
    unfold testAmount
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by positivity : 0≤T*((∫ x, ‖h x‖)*(1+H))),
        ENNReal.ofReal_mul ht.le,ENNReal.ofReal_mul hL,ENNReal.ofReal_mul hc₀,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hm₀ hp₀.le,
        ofReal_integral_norm_eq_lintegral_eNorm hi, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl
      (lintegral_weight_rpow_le hα₀.le hβ ha.le hp)) le_rfl

end Profile
end White
end NonlinearEW
