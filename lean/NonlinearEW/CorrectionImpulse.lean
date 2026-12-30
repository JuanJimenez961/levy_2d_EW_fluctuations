import NonlinearEW.CorrectionIntegrable

/-! Removing the bound on the quadratic observable by absolute integrability. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def clip (k : ℕ) (x : ℝ) := max (-(k:ℝ)) (min k x)

lemma clip_small (k : ℕ) (x : ℝ) : |clip k x| ≤ |x| := by
  rcases le_total x (k:ℝ) with h|h
  · rw [clip,min_eq_right h]
    rcases le_total (-(k:ℝ)) x with h'|h'
    · rw [max_eq_right h']
    · rw [max_eq_left h',abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      linarith [neg_le_abs x]
  · rw [clip,min_eq_left h,max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) k]),
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact h.trans (le_abs_self x)

lemma clip_big (k : ℕ) (x : ℝ) : |clip k x| ≤ k :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (min_le_left _ _)⟩

lemma clip_conv (x : ℝ) : Tendsto (fun k => clip k x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with k hk
  rw [clip,min_eq_right (abs_le.mp hk).2,max_eq_right (abs_le.mp hk).1]

def ψ (F : ℝ → ℝ) (k : ℕ) (j s : ℝ) := F j * clip k s
def ψlim (F : ℝ → ℝ) (j s : ℝ) := F j * s

lemma ψ_meas (hm : Measurable F) (k : ℕ) : Measurable (uncurry (ψ F k)) :=
  (hm.comp measurable_fst).mul (measurable_const.max (measurable_const.min measurable_snd))

lemma ψ_bound (h : ∀ x, |F x| ≤ 1) (k : ℕ) (j s : ℝ) :
    |ψ F k j s| ≤ min |s| (k:ℝ) := by
  rw [ψ,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h _)).trans
    (le_min (clip_small k s) (clip_big k s))

variable (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α))
  (hm : Measurable F) (h : ∀ x, |F x| ≤ 1) (hf : Measurable f)
  (hr : ∀ᵐ z ∂intensity 2 α, RowOK P N α L C z) (hl : ∀ z y, |L z y| ≤ C)

include hL hN hm h hl in
lemma impulse_conv {z y : Z} (hz : RowOK P N α L C z) (hy : RowOK P N α L C y)
    (hf : Measurable f) :
    Tendsto (fun n => impulse P N α L f (ψ F n) z y) atTop
      (𝓝 (impulse P N α L f (ψlim F) z y)) := by
  have hj := single_meas (N:=N) α hf
  have hs := double_meas (N:=N) α hL.meas
  have hv := variation_meas (N:=N) α hL z
  have hw := variation_meas (N:=N) α hL y
  obtain ⟨hi,_⟩ := U_bound hL hN hz hy hl
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi ?_ ?_
  · have hn := ψ_meas hm n
    exact (((hn.comp (((hj.add_const _).add_const _).prodMk
        ((hs.add hw).add (hv.add_const _)))).sub (hn.comp ((hj.add_const _).prodMk
        (hs.add hw)))).sub ((hn.comp ((hj.add_const _).prodMk (hs.add hv))).sub
        (hn.comp (hj.prodMk hs)))).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun ω => twice_le (H:=ψ F n)
      (fun j s => (ψ_bound h n j s).trans (min_le_left _ _)) _ _ _ _ _ _ _
  · filter_upwards with ω
    exact (((clip_conv _).const_mul _).sub ((clip_conv _).const_mul _)).sub
      (((clip_conv _).const_mul _).sub ((clip_conv _).const_mul _))

include hL hN h hl in
lemma impulse_bound (k : ℕ) {z y : Z} (hz : RowOK P N α L C z)
    (hy : RowOK P N α L C y) (f : Z → ℝ) :
    |impulse P N α L f (ψ F k) z y| ≤ rowCost P N α L C := by
  obtain ⟨hi,hu⟩ := U_bound hL hN hz hy hl
  refine abs_integral_le_integral_abs.trans (le_trans ?_ hu)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi
    (ae_of_all _ fun _ => twice_le (H:=ψ F k)
      (fun j s => (ψ_bound h k j s).trans (min_le_left _ _)) _ _ _ _ _ _ _)

end NonlinearEW.Sharp.Correction
