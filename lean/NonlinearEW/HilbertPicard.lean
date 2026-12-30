import NonlinearEW.HilbertBridge

/-!
# The excess moment caused by large marks

Keep the leading term of the two-layer StablePAM estimate exactly.
The remaining Picard terms are controlled by a geometric bound with
a factor equal to the large-mark moment.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sobolev.High
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {ν : Measure ℝ} [SFinite ν]
  {w : ℝ → ℝ≥0∞} {c K p e T : ℝ} {κ : ℝ≥0∞}

def budget (e T : ℝ) :=
  8 * (2 * Real.exp T) * (heatChaosHp 2 e * T^(2-e) / (2-e))

lemma budget_nonneg (he : 0 < e) (he2 : e < 2) (hT : 0 ≤ T) : 0 ≤ budget e T := by
  have h := heatChaosHp_pos (d:=2) he
  have h' := sub_pos.mpr he2
  unfold budget
  positivity

lemma clock_bound (he : 0 < e) (he2 : e < 2) (q : SpaceTime 2)
    (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    (∫⁻ s in Ioo 0 q.1, ∫⁻ y, (8:ℝ≥0∞) * bridge e s y q) ≤
      ENNReal.ofReal (budget e T) := by
  let D := ENNReal.ofReal (8 * (2 * Real.exp T))
  have hd : D ≠ ∞ := ENNReal.ofReal_ne_top
  refine le_trans (b := D * ∫⁻ s in Ioo 0 q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ e) ?_ ?_
  · rw [← lintegral_const_mul' _ _ hd]
    refine setLIntegral_mono' measurableSet_Ioo (fun s hs => ?_)
    rw [← lintegral_const_mul' _ _ hd]
    refine lintegral_mono (fun y => ?_)
    rw [bridge,← mul_assoc]
    apply mul_le_mul' _ le_rfl
    have hl : q.1-s ≤ T := (sub_le_self _ hs.1.le).trans ht
    dsimp only [D]
    rw [ENNReal.ofReal_mul (show 0 ≤ (8:ℝ) by norm_num),ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by gcongr))
  · have hg : heatChaosGamma 2 e = 2-e := by unfold heatChaosGamma; push_cast; ring
    rw [lintegral_heat_pow_flat he (by rw [hg]; linarith) hq,hg,budget,
      ENNReal.ofReal_mul (show 0 ≤ 8 * (2 * Real.exp T) by positivity)]
    apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hq ht (by linarith)) (heatChaosHp_pos he).le) (by linarith)

def iterate (w : ℝ → ℝ≥0∞) (c : ℝ) (κ : ℝ≥0∞) (e : ℝ) (m : Measure Profile.Z) (k : ℕ) (q : SpaceTime 2) :=
  BK heat w 0 (fun _ => 1) volume c (e-1) κ m k q

lemma iter_meas (hw : Measurable w) (c e : ℝ) (κ : ℝ≥0∞) (k : ℕ) :
    Measurable (fun u : SpaceTime 2 × Ω => iterate w c κ e (N u.2) k u.1) :=
  measurable_BK_kernel heat w 0 (fun _ => 1) measurable_heat hw measurable_const c (e-1) κ N k

def interaction (w : ℝ → ℝ≥0∞) (c : ℝ) (κ : ℝ≥0∞) (e : ℝ) (m : Measure Profile.Z) (k : ℕ) (q z : SpaceTime 2) :=
  solK heat w c m z q ^ e * iterate w c κ e m k z

lemma interact_meas (hw : Measurable w) (c e : ℝ) (κ : ℝ≥0∞) (k : ℕ) (q : SpaceTime 2) :
    Measurable (fun u : SpaceTime 2 × Ω => interaction w c κ e (N u.2) k q u.1) := by
  have h := (measurable_solK_kernel heat w measurable_heat hw c N).comp
    (show Measurable (fun u : SpaceTime 2 × Ω => ((u.1,q),u.2)) by fun_prop)
  simp only [comp_def] at h
  exact (h.pow_const e).mul (iter_meas hw c e κ k)

lemma iter_step (hw : Measurable w) (c e : ℝ) (κ : ℝ≥0∞) (k : ℕ) (q : SpaceTime 2) :
    (∫⁻ ω, iterate w c κ e (N ω) (k+1) q ∂P) =
      (∫⁻ ω, sol heat w 0 (fun _ => 1) c (N ω) q ^ e ∂P) +
      κ * ∫⁻ s in Ioo 0 q.1, ∫⁻ v, ∫⁻ ω, interaction w c κ e (N ω) k q (s,v) ∂P := by
  let G := fun u : SpaceTime 2 × Ω => interaction w c κ e (N u.2) k q u.1
  let τ := ((volume : Measure ℝ).restrict (Ioo 0 q.1)).prod (volume : Measure (Space 2))
  have hm : Measurable G := interact_meas hw c e κ k q
  have hi := measurable_lintegral_Ioo_lintegral (lam := (volume : Measure (Space 2))) 0
    (T := fun _ : Ω => q.1) measurable_const hm
  have hu := (measurable_sol_kernel heat w 0 (fun _ => 1) measurable_heat hw
    measurable_const c N).comp (show Measurable (fun ω : Ω => (q,ω)) by fun_prop)
  simp only [Function.comp_def] at hu
  have ht (ω) : iterate w c κ e (N ω) (k+1) q =
      sol heat w 0 (fun _ => 1) c (N ω) q ^ e + κ *
        ∫⁻ s in Ioo 0 q.1, ∫⁻ v, G ((s,v),ω) := by
    simp only [iterate, BK_succ,show 1+(e-1)=e by ring,G,interaction]
  rw [lintegral_congr ht,lintegral_add_left (hu.pow_const e),lintegral_const_mul _ hi]
  have ht' (ω) : (∫⁻ s in Ioo 0 q.1, ∫⁻ v, G ((s,v),ω)) = ∫⁻ z, G (z,ω) ∂τ :=
    (lintegral_prod _ (hm.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm
  rw [lintegral_congr ht',lintegral_lintegral_swap (f := fun ω z => G (z,ω))
    (hm.comp measurable_swap).aemeasurable]
  exact congrArg (fun x => _ + κ * x)
    (lintegral_prod _ hm.lintegral_prod_right'.aemeasurable)
theorem iterate_excess
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod ((volume : Measure (Space 2)).prod ν)))
    (hw : Measurable w) (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (hp : 1 < p) (hp2 : p < 2) (hK : 0 ≤ K)
    (hκ : (∫⁻ z, w z ^ p ∂ν) ≤ ENNReal.ofReal K)
    (hs : 8*K*Real.Gamma (2-p) ≤ 1) (he : 0 < e) (hep : e < p)
    (hsmall : ∀ q : SpaceTime 2, 0 ≤ q.1 → q.1 ≤ T →
      (∫⁻ ω, sol heat w 0 (fun _ => 1) c (N ω) q ^ e ∂P) ≤ 4)
    (hlarge : κ * ENNReal.ofReal (budget e T) ≤ 4)
    (k : ℕ) (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    (∫⁻ ω, iterate w c κ e (N ω) k q ∂P) ≤
      (∫⁻ ω, sol heat w 0 (fun _ => 1) c (N ω) q ^ e ∂P) +
        κ * ENNReal.ofReal (budget e T) := by
  induction k generalizing q with
  | zero => simp [iterate,BK]
  | succ k ih =>
    rw [iter_step hw c e κ k q]
    apply add_le_add le_rfl (mul_le_mul' le_rfl _)
    apply le_trans _ (clock_bound he (hep.trans hp2) q hq ht)
    apply setLIntegral_mono' measurableSet_Ioo
    intro s h
    refine lintegral_mono fun v => ?_
    let H := fun m => iterate w c κ e m k (s,v)
    have hm := (iter_meas (N := N) hw c e κ k).comp
      (show Measurable (fun ω : Ω => ((s,v),ω)) by fun_prop)
    simp only [Function.comp_def] at hm
    apply (bridge_weighted hM hw hc hC hp hp2 hK hκ hs he hep H hm
      (fun ω z hz => BK_add_dirac heat w 0 (fun _ => 1) c (e-1) κ (N ω) z k (s,v) hz.le)
      v q h.2.le).trans
    have hs' : s ≤ T := h.2.le.trans ht
    apply mul_le_mul' _ le_rfl
    exact (ih (s,v) h.1.le hs').trans
      ((add_le_add (hsmall (s,v) h.1.le hs') hlarge).trans_eq (by norm_num))

theorem iterate_sup_excess
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod ((volume : Measure (Space 2)).prod ν)))
    (hw : Measurable w) (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (hp : 1 < p) (hp2 : p < 2) (hK : 0 ≤ K)
    (hκ : (∫⁻ z, w z ^ p ∂ν) ≤ ENNReal.ofReal K)
    (hs : 8*K*Real.Gamma (2-p) ≤ 1) (he : 0 < e) (hep : e < p)
    (hsmall : ∀ q : SpaceTime 2, 0 ≤ q.1 → q.1 ≤ T →
      (∫⁻ ω, sol heat w 0 (fun _ => 1) c (N ω) q ^ e ∂P) ≤ 4)
    (hlarge : κ * ENNReal.ofReal (budget e T) ≤ 4)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) (ht : q.1 ≤ T) :
    (∫⁻ ω, ⨆ k, iterate w c κ e (N ω) k q ∂P) ≤
      (∫⁻ ω, sol heat w 0 (fun _ => 1) c (N ω) q ^ e ∂P) +
        κ * ENNReal.ofReal (budget e T) := by
  have hm (k) : Measurable (fun ω => iterate w c κ e (N ω) k q) := by
    have h := (iter_meas (N := N) hw c e κ k).comp
      (show Measurable (fun ω : Ω => (q,ω)) by fun_prop)
    exact h
  rw [lintegral_iSup hm (monotone_nat_of_le_succ fun k ω =>
    BK_le_succ heat w 0 (fun _ => 1) c (e-1) κ (N ω) k q)]
  exact iSup_le fun k => iterate_excess hM hw hc hC hp hp2 hK hκ hs he hep
    hsmall hlarge k q hq ht

end NonlinearEW.Sobolev.High
