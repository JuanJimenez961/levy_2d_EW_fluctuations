import NonlinearEW.CorrectionSecondDual

/-! A rectangular Taylor estimate that retains the mean of the second derivative. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

variable {d e : ℝ → ℝ}

lemma rect (h : Smooth F d e C) (x u v : ℝ) :
    |delta F u v x - u*v*e x| ≤ C * |u| * |v| * (|u|+|v|) := by
  let G := fun s => F (s+u)-F s
  let G' := fun s => d (s+u)-d s
  let G'' := fun s => e (s+u)-e s
  have hd (t : ℝ) : HasDerivAt G (G' t) t :=
    (HasDerivAt.comp_add_const t u (h.first (t+u))).sub (h.first t)
  have he (t : ℝ) : HasDerivAt G' (G'' t) t :=
    (HasDerivAt.comp_add_const t u (h.second (t+u))).sub (h.second t)
  have hb (t : ℝ) : |G'' t| ≤ C*|u| := by
    simpa only [add_sub_cancel_left] using h.lip (t+u) t
  have h₁ : |delta F u v x-v*G' x| ≤ C*|u|/2*v^2 := by
    change |G (x+v)-G x-v*G' x| ≤ _
    apply abs_le.mpr
    constructor
    · have hx := Bias.quadratic hd he x v (C:=-(C*|u|))
        (fun _ _ => (abs_le.mp (hb _)).1)
      linarith only [hx]
    · have hx := Bias.quadratic (f:=fun s => -G s) (d:=fun s => -G' s) (e:=fun s => -G'' s)
        (fun t => (hd t).neg) (fun t => (he t).neg) x v (C:=-(C*|u|))
        (fun _ _ => neg_le_neg (abs_le.mp (hb _)).2)
      linarith only [hx]
  have h₂ : |G' x-u*e x| ≤ C*|u| * |u| := by
    have hx (s : ℝ) : HasDerivAt (fun s => d s - s * e x) (e s - e x) s := by
      simpa only [one_mul,Pi.sub_def] using! (h.second s).sub ((hasDerivAt_id' s).mul_const (e x))
    have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun s => d s-s*e x) (f':=fun s => e s-e x) (C:=C*|u|)
      (fun s _ => (hx s).hasDerivWithinAt)
      (s:=Set.Icc (x-|u|) (x+|u|)) (fun s hs => by
        rw [Real.norm_eq_abs]
        refine (h.lip s x).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ?_) h.nn)
        constructor <;> linarith [hs.1,hs.2])
      (convex_Icc _ _) (show x ∈ Set.Icc (x-|u|) (x+|u|) from
        ⟨by linarith [abs_nonneg u],by linarith [abs_nonneg u]⟩)
      (show x+u ∈ Set.Icc (x-|u|) (x+|u|) from
        ⟨by linarith [neg_le_abs u],by linarith [le_abs_self u]⟩)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left,
      show d (x+u)-(x+u)*e x-(d x-x*e x) = G' x-u*e x by unfold G'; ring] at hv
    exact hv
  rw [show delta F u v x-u*v*e x =
    (delta F u v x-v*G' x)+v*(G' x-u*e x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg v))).trans ?_
  rw [← sq_abs v]
  have := h.nn
  nlinarith only [show 0 ≤ C * |u| * |v| ^ 2 by positivity]

lemma max_int {Y : Ω → ℝ} (hY : ∀ ω, |Y ω| ≤ C) : |∫ ω, Y ω ∂P| ≤ C := by
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=P) (f:=Y) (C:=C)
      (ae_of_all P (fun ω => hY ω)))

lemma rect_average (h : Smooth F d e C) {J : Ω → ℝ} (hj : Measurable J) (u v : ℝ) :
    |∫ ω, delta F u v (J ω) ∂P| ≤
    |∫ ω, e (J ω) ∂P| * |u| * |v| + C * |u| * |v| * (|u|+|v|) := by
  have hm : Continuous F := continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt
  have he : Continuous e := (LipschitzWith.of_dist_le_mul (K:=⟨C,h.nn⟩) (fun x y =>
    by simp only [Real.dist_eq];exact h.lip x y)).continuous
  have hi := (integrable_const (μ:=P) (C*|u| * |v|)).mono'
    (((delta_meas hm.measurable u v).comp hj).aestronglyMeasurable)
    (ae_of_all P fun ω => Bias.mixed h.first h.second h.be u v (J ω))
  have hi' := (integrable_const (μ:=P) C).mono'
    ((he.measurable.comp hj).aestronglyMeasurable) (ae_of_all P fun ω => h.be (J ω))
  have hu := max_int (P:=P) (Y:=fun ω => delta F u v (J ω)-u*v*e (J ω))
    (fun ω => rect h (J ω) u v)
  erw [integral_sub hi (hi'.const_mul (u*v)),integral_const_mul] at hu
  simp only [Function.comp_apply] at hu
  have ht := abs_add_le (u*v*∫ ω, e (J ω) ∂P)
    ((∫ ω, delta F u v (J ω) ∂P) - u*v*∫ ω, e (J ω) ∂P)
  rw [add_sub_cancel,abs_mul,abs_mul,mul_comm (|u| * |v|), ← mul_assoc] at ht
  exact ht.trans (add_le_add le_rfl hu)

end NonlinearEW.Sharp.Correction
