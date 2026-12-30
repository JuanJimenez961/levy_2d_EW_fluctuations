import NonlinearEW.CoupledTruncate
import NonlinearEW.CorrectionTailCharacteristic

/-! A bound for changing an input test without changing the solution or its noise. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledLaw
open NonlinearEW.Positive NonlinearEW.Positive.Normal

variable {ι : Type*} [Fintype ι] {d : ι → Flat.Probe} {c : ι → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N] {X Y R S : Ω → ℝ}
  {t G H U V T H' U' V' α β κ E D L K κ₀ A q ρ : ℝ} {x : Mesh q A D E}
  {B F : ℝ × Plane → ℝ}

open Sharp.Expansion Sharp.Correction

lemma distance_sq (u x y z : ℝ) :
    ‖phase u (x+y) - phase u (x+z)‖^2 = 2 - 2 * (phase u (y-z)).re := by
  have h (a : ℝ) : Complex.normSq (phase u a) = 1 := by
    rw [← Complex.sq_norm, phase, Complex.norm_exp_ofReal_mul_I,one_pow]
  rw [Complex.sq_norm,Complex.normSq_sub,h,h]
  have he : phase u (x+y) * (starRingEnd ℂ) (phase u (x+z)) = phase u (y-z) := by
    simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

lemma change_input (u : ℝ) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable R)
    {ε : ℝ} (he : 0 < ε)
    (hs : 2 - 2 * (charFun (P.map (fun ω => Y ω - R ω)) u).re ≤ ε^2) :
    dist (charFun (P.map (fun ω => X ω + Y ω)) u)
      (charFun (P.map (fun ω => X ω + R ω)) u) ≤ ε := by
  have hxy : Measurable (fun ω => X ω+Y ω) := hX.add hY
  have hxz : Measurable (fun ω => X ω+R ω) := hX.add hZ
  have hyz : Measurable (fun ω => Y ω-R ω) := hY.sub hZ
  rw [dist_eq_norm, charFun_phase hxy.aemeasurable,
    charFun_phase hxz.aemeasurable,← integral_sub
    (phase_int (P:=P) u hxy.aemeasurable) (phase_int (P:=P) u hxz.aemeasurable)]
  have hd := (phase_int (P:=P) u hxy.aemeasurable).sub
    (phase_int (P:=P) u hxz.aemeasurable)
  have hf := phase_int (P:=P) u hyz.aemeasurable
  have hsq : Integrable (fun ω => ‖phase u (X ω + Y ω)-phase u (X ω+R ω)‖^2) P := by
    simp_rw [distance_sq]
    exact (integrable_const _).sub (hf.re.const_mul _)
  have hv : v P (fun ω => ‖phase u (X ω + Y ω) - phase u (X ω+R ω)‖) ≤ ε^2 := by
    rw [charFun_phase hyz.aemeasurable,int_re hf] at hs
    simp only [v,distance_sq]
    have hi : Integrable (fun ω => 2 * (phase u (Y ω - R ω)).re) P := hf.re.const_mul _
    rw [integral_sub (integrable_const (2:ℝ)) hi,integral_const_mul,
      integral_const,probReal_univ,one_smul]
    exact hs
  exact (norm_integral_le_integral_norm _).trans
    (by simpa only [Pi.sub_apply,abs_norm] using integral_abs_le hd.norm hsq he hv)

lemma sub_integrals {A B : Test 2} (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hX : IsIntegral A α N P X) (hY : IsIntegral B α N P Y) :
    IsIntegral (Coupled.addTest A B.opposite) α N P (fun ω => X ω - Y ω) := by
  have he : Joint.combined (fun i : Bool => cond i A B) (fun i => cond i 1 (-1)) =
      Coupled.addTest A B.opposite := by
    have ext (C D : Test 2) (he : C.val = D.val) : C = D := by
      cases C; cases D; congr
    apply ext
    funext q
    rw [Coupled.addTest_val]
    simp [Joint.combined,Joint.combo,Test.opposite]
  have hz := Joint.integral_linear (fun i : Bool => cond i A B) (fun i => cond i 1 (-1))
    hN ha (X := fun i => cond i X Y) (by intro i; cases i; exact hY; exact hX)
  rw [he] at hz
  simpa [sub_eq_add_neg] using hz


lemma gaussian_continuous (u : ℝ) {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k => charFun (gaussianReal 0 (a k).toNNReal) u)
      atTop (𝓝 (charFun (gaussianReal 0 b.toNNReal) u)) := by
  have hc : Continuous (fun v : ℝ => charFun (gaussianReal 0 v.toNNReal) u) := by
    simp_rw [charFun_gaussianReal, Real.coe_toNNReal']
    exact Complex.continuous_exp.comp (continuous_const.sub
      (((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul
        continuous_const).div_const _))
  exact (hc.tendsto b).comp ha

lemma transfer {χ : ℕ → ℂ} {χ' ψ : ℕ → ℕ → ℂ} {z w : ℕ → ℂ} {c : ℂ}
    (hz : Tendsto z atTop (𝓝 c)) (hw : Tendsto w atTop (𝓝 1))
    (hχ : ∀ k, Tendsto (χ' k) atTop (𝓝 (z k))) (hψ : ∀ k, Tendsto (ψ k) atTop (𝓝 (w k)))
    (hb : ∀ k n ε, 0 < ε → 2-2*(ψ k n).re ≤ ε^2 → dist (χ' k n) (χ n) ≤ ε) :
    Tendsto χ atTop (𝓝 c) := by
  have aux (a : ℕ → ℂ) (b : ℂ) (h : Tendsto a atTop (𝓝 b)) :
      Tendsto (fun k => 2 - 2*(a k).re) atTop (𝓝 (2 - 2*b.re)) :=
    (tendsto_const_nhds (x := (2:ℝ))).sub
      (((Complex.continuous_re.tendsto b).comp h).const_mul 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  have hq' : 2-2*(1:ℂ).re < (ε/4)^2 := by simp; positivity
  obtain ⟨k,hk,hz'⟩ := (((aux w 1 hw).eventually_lt_const hq').and
    (Metric.tendsto_nhds.mp hz (ε/4) hq)).exists
  filter_upwards [((aux _ _ (hψ k)).eventually_lt_const hk),
     Metric.tendsto_nhds.mp (hχ k) (ε/4) hq] with n hn hn'
  have h₁ := hb k n (ε/4) hq hn.le
  rw [dist_comm] at h₁
  calc
    _ ≤ dist (χ n) (χ' k n) + dist (χ' k n) c := dist_triangle _ _ _
    _ ≤ ε/4 + (dist (χ' k n) (z k) + dist (z k) c) := add_le_add h₁ (dist_triangle _ _ _)
    _ < ε := by linarith


end NonlinearEW.CoupledLaw
