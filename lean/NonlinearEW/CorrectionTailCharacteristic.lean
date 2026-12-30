import NonlinearEW.CorrectionTailLinear

/-!
# Characteristic functions and quantitative removal of the upper mark cutoff
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b M : ℝ} (D : Flat.Probe)

def linearCF (P : Measure Ω) (N : Kernel Ω Z) (α M u : ℝ) :=
  ∫ ω, phase u (linear D P N α (ceiling α M) ω) ∂P

def cappedCF (P : Measure Ω) (N : Kernel Ω Z) (α β M u : ℝ) :=
  ∫ ω, phase u (truncated D N α β (ceiling α M) ω) ∂P

def fullCF (P : Measure Ω) (N : Kernel Ω Z) (α β u : ℝ) :=
  ∫ ω, phase u (D.fluctuation N α β ω) ∂P

omit [IsProbabilityMeasure P] in
lemma charFun_phase {X : Ω → ℝ} (hX : AEMeasurable X P) (u : ℝ) :
    charFun (P.map X) u = ∫ ω, phase u (X ω) ∂P := by
  rw [charFun_apply_real,integral_map hX (by fun_prop)]
  simp only [phase,Complex.ofReal_mul]

omit [IsProbabilityMeasure P] in
theorem charFun_full (P : Measure Ω) (N : Kernel Ω Z) [IsSFiniteKernel N] (α β u : ℝ) :
    charFun (P.map (D.fluctuation N α β)) u = fullCF D P N α β u := by
  have hm : Measurable (D.fluctuation N α β) := by
    rw [← D.normalization]
    exact D.data.normalized_meas
  exact charFun_phase hm.aemeasurable u

theorem charFun_mild (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hβ : 0 < β) (u : ℝ) :
    charFun (P.map (Flat.mildObservation D N α β)) u = fullCF D P N α β u := by
  rw [←Measure.map_congr (Flat.tested_mild_eq D hN ha hβ.le),charFun_full]

lemma phase_lip (u x y : ℝ) : ‖phase u x - phase u y‖ ≤ |u| * |x-y| := by
  have h : LipschitzWith 1 (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ)
    · exact fun v => ((((hasDerivAt_id (v:ℂ)).comp_ofReal).mul_const Complex.I).cexp).differentiableAt
    · intro v
      have hd : HasDerivAt (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I))
          (Complex.exp ((v:ℂ)*Complex.I)*Complex.I) v := by
        simpa using! (((hasDerivAt_id (v:ℂ)).mul_const Complex.I).cexp).comp_ofReal
      rw [hd.deriv]
      change ‖Complex.exp ((v:ℂ)*Complex.I)*Complex.I‖ ≤ (1:ℝ)
      simp [Complex.norm_exp_ofReal_mul_I]
  simpa only [phase,dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul,←mul_sub,abs_mul]
    using h.dist_le_mul (u*x) (u*y)

lemma compare_phase {X Y : Ω → ℝ} (hx : AEMeasurable X P) (hy : AEMeasurable Y P)
    (hi : Integrable (X - Y) P) (u : ℝ) :
    ‖(∫ ω, phase u (X ω) ∂P) - ∫ ω, phase u (Y ω) ∂P‖ ≤ |u| * ∫ ω, |X ω - Y ω| ∂P := by
  rw [←integral_sub (phase_int u hx) (phase_int u hy),←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono ((phase_int u hx).sub (phase_int u hy)).norm (hi.abs.const_mul _)
    (fun ω => phase_lip u (X ω) (Y ω))

theorem solution_cf_tail (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (hβ : 0 < β) (hM : 1 ≤ M) (u : ℝ) :
    ‖fullCF D P N α β u - cappedCF D P N α β M u‖ ≤
      |u| * (escapeCost D * size α M) := by
  obtain ⟨hi,he⟩ := solution_tail D hN ha hb hβ hM
  have hm : Measurable (D.fluctuation N α β) := by
    rw [← D.normalization]
    exact D.data.normalized_meas
  exact (compare_phase hm.aemeasurable (truncated_meas D _ _ _ _).aemeasurable hi u).trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

theorem linear_cf_tail (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (hM : 1 ≤ M) (u : ℝ) :
    ‖signedCF D.data.o.asTest α u - linearCF D P N α M u‖ ≤
      |u| * (linearCost D * size α M) := by
  obtain ⟨X,hX,hc⟩ := NonlinearEW.exists_integral D.data.o.asTest hN ha hb
  obtain ⟨hi,he⟩ := linear_tail D hN ha hb hM hX
  have hm := (linear_spec D hN ha hb (cap_pos ha hb hM)).mem.aestronglyMeasurable.aemeasurable
  rw [←hc u,charFun_phase hX.meas.aemeasurable]
  exact (compare_phase hX.meas.aemeasurable hm hi u).trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

def tailConstant (u : ℝ) := |u| * (escapeCost D + linearCost D)

lemma tailConstant_nn (u : ℝ) : 0 ≤ tailConstant D u :=
  mul_nonneg (abs_nonneg _) (add_nonneg (escapeCost_nn D) (linearCost_nn D))

theorem real_tail (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : α < 2) (hβ : 0 < β) (hM : 1 ≤ M) (u : ℝ) :
    |((fullCF D P N α β u).re - (signedCF D.data.o.asTest α u).re) -
      ((cappedCF D P N α β M u).re - (linearCF D P N α M u).re)| ≤
      tailConstant D u * size α M := by
  rw [sub_sub_sub_comm,←Complex.sub_re,←Complex.sub_re]
  refine (abs_sub _ _).trans ((add_le_add
    ((Complex.abs_re_le_norm _).trans (solution_cf_tail D hN ha hb hβ hM u))
    ((Complex.abs_re_le_norm _).trans (linear_cf_tail D hN ha hb hM u))).trans_eq ?_)
  unfold tailConstant
  ring

end NonlinearEW.Sharp.Correction
