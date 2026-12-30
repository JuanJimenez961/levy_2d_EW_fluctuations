import NonlinearEW.SharpSecondDomain

/-!
# Pairing a predictable integral against a bounded function of the linear convolution
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

variable {f g H : Z → ℝ} {G : Z → Env → ℝ} {F : ℝ → ℝ}

lemma inserted_meas {X : Env → ℝ}
    (h : ∀ K : Kernel (Z × Ω) Z, [IsSFiniteKernel K] → Measurable fun u => X (K u)) :
    Measurable fun u : Z × Ω => X (N u.2 + Measure.dirac u.1) := by
  let L := N.comap (@Prod.snd Z Ω) measurable_snd + Kernel.deterministic (@Prod.fst Z Ω) measurable_fst
  have hk (u : Z × Ω) : L u = N u.2 + Measure.dirac u.1 := by
    rw [show L = _ from rfl,add_apply,Kernel.comap_apply,Kernel.deterministic_apply]
  simp_rw [← hk]
  exact h L

lemma First.dual (hG : First N P α G) (hN : SatisfiesMecke N P (intensity 2 α))
    (hm : Measurable f) (hi : Integrable f (intensity 2 α))
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) :
    (∫ ω, compInt G (intensity 2 α) (N ω) * F (single α f (N ω)) ∂P) =
      ∫ z, ∫ ω, G z (N ω) * (F (single α f (N ω) + f z) - F (single α f (N ω))) ∂P
        ∂intensity 2 α := by
  have hd := inserted_meas (N:=N) (X:=single α f) fun _ _ => single_meas α hm
  rw [compInt_mul_observable hN hG.meas hG.pred hG.finite (fun n => F (single α f n))
    (hF.comp (single_meas α hm)) (hF.comp hd) (fun _ => hB _)]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards [single_insert hN hm hi] with ω hω
  rw [hω z]

lemma single_dual (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : Measurable g) (ig : Integrable g (intensity 2 α))
    (hm : Measurable f) (hi : Integrable f (intensity 2 α))
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) :
    (∫ ω, single α g (N ω) * F (single α f (N ω)) ∂P) =
      ∫ z, g z * ∫ ω, (F (single α f (N ω) + f z) - F (single α f (N ω))) ∂P
        ∂intensity 2 α := by
  simpa only [integral_const_mul,single] using (First.const hg ig).dual hN hm hi hF hB

lemma deterministic_pair (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : Measurable g) (ig : Integrable g (intensity 2 α))
    (hm : Measurable f) (hi : Integrable f (intensity 2 α))
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ C)
    (hl : ∀ x u, |F (x+u) - F x| ≤ M * |u|)
    (im : Integrable (fun z => |g z| * |f z|) (intensity 2 α)) :
    |∫ ω, single α g (N ω) * F (single α f (N ω)) ∂P| ≤
      M * ∫ z, |g z| * |f z| ∂intensity 2 α := by
  rw [single_dual hN hg ig hm hi hF hB,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (im.const_mul M) ?_)
  filter_upwards with z
  rw [abs_mul,mul_left_comm M]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
  have h := integral_mono_of_nonneg (μ:=P)
    (ae_of_all P (fun ω => abs_nonneg (F (single α f (N ω)+f z) - F (single α f (N ω)))))
    (integrable_const (M * |f z|)) (ae_of_all _ fun _ => hl _ _)
  simpa only [integral_const,probReal_univ,one_smul] using h

end NonlinearEW.Sharp
