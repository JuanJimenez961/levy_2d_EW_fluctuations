import NonlinearEW.OrderedPieces

/-!
# Product formulas on consecutive time intervals

The compensated-integral identity is pathwise on each configuration
fixed by finitization. It uses no stochastic Fubini or regularity
assumption on the two kernels. The deterministic identity includes a
test on the whole path, needed for pairing the product against a third
kernel.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}

theorem I_earlier (h : Inside k (past s) F) (hst : s ≤ t) (m : Env X) :
    I μ k t F m = I μ k s F m := by
  cases k with
  | zero => rfl
  | succ k =>
    have he : step μ k t F = step μ k s F := by
      funext z n
      by_cases hz : z.1 < s
      · rw [step_lt (hz.trans_le hst),step_lt hz]
      rw [step_not_lt hz]
      by_cases hw : z.1 < t
      · rw [step_lt hw,h.slice_zero hz,I_zero_kernel]
      exact step_not_lt hw _
    rw [I_succ,I_succ,he]

theorem I_concat (h : Inside k (future s) F) (h' : Inside l (past s) G)
    (hst : s ≤ t) {m : Env X} (hm : finitize μ m = m) :
    I μ (k+l) t (concat k F G) m = I μ k t F m * I μ l s G m := by
  induction k generalizing t F with
  | zero =>
    rw [zero_add,show concat 0 F G = fun p => F 0 * G p by funext p; simp [concat],
      I_const_mul,I_earlier h' hst,I_zero]
  | succ k ih =>
    have he (z : Atom X) :
        step μ (k+l) t (concat (k+1) F G) z m = step μ k t F z m * I μ l s G m := by
      by_cases hz : z.1 < t
      · rw [step_lt hz,step_lt hz,slice_concat]
        by_cases hs : s < z.1
        · exact ih (h.slice z) hs.le
        rw [h.slice_zero hs,I_zero_kernel,zero_mul]
        rw [show concat k 0 G = 0 by funext p; simp [concat],I_zero_kernel]
      · rw [step_not_lt hz,step_not_lt hz,zero_mul]
    rw [Nat.succ_add,I_succ,I_succ,hm]
    simp only [compInt,he,integral_mul_const,sub_mul]

omit [IsSFiniteKernel N] in
theorem I_concat_ae (hN : SatisfiesMecke N P μ)
    (h : Inside k (future s) F) (h' : Inside l (past s) G) (hst : s ≤ t) :
    (fun ω => I μ (k+l) t (concat k F G) (N ω)) =ᵐ[P]
      fun ω => I μ k t F (N ω) * I μ l s G (N ω) := by
  filter_upwards [ae_finitize_eq hN] with ω hw
  exact I_concat h h' hst hw

variable {f g W : Path X → ℝ≥0∞}

omit [SigmaFinite μ] in
theorem earlier_lintegral (h : Inside k (past s) f) (hst : s ≤ t) :
    (∫⁻ p, f p ∂simplex μ k t) = ∫⁻ p, f p ∂simplex μ k s := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [simplex,← lintegral_indicator (measurable_before _ _)]
    apply lintegral_congr
    intro p
    by_cases hf : f p = 0
    · simp [indicator,hf]
    have hp : (p 0).1 < s := h.head hf
    by_cases hb : before k (p 0).1 (rest p)
    · rw [indicator_of_mem (show before (k+1) t p from ⟨hp.trans_le hst,hb⟩),
        indicator_of_mem (show before (k+1) s p from ⟨hp,hb⟩)]
    · rw [indicator_of_notMem (show ¬before (k+1) t p from fun he => hb he.2),
        indicator_of_notMem (show ¬before (k+1) s p from fun he => hb he.2)]

theorem splice_lintegral (hf : Measurable f) (hg : Measurable g) (hw : Measurable W)
    (h : Inside k (future s) f) (h' : Inside l (past s) g) (hst : s ≤ t) :
    (∫⁻ p, W p * (f (front k p) * g (back k p)) ∂simplex μ (k+l) t) =
      ∫⁻ p, ∫⁻ q, W (splice k p q) * (f p * g q) ∂simplex μ l s ∂simplex μ k t := by
  induction k generalizing t f W with
  | zero =>
    have hh : Inside l (past s) (fun p => W p * (f 0 * g p)) :=
      h'.of_nonzero fun p hn he => hn (by simp [he])
    have hm : Measurable (fun p => ∫⁻ q, W (splice 0 p q) * (f p * g q) ∂simplex μ l s) :=
      (show Measurable (fun a : Path X × Path X => W (splice 0 a.1 a.2) * (f a.1 * g a.2))
       from (hw.comp (measurable_splice 0 measurable_fst measurable_snd)).mul
         ((hf.comp measurable_fst).mul (hg.comp measurable_snd))).lintegral_prod_right'
    rw [zero_add,simplex_zero,lintegral_dirac' _ hm]
    simp only [front_zero,back_zero,splice]
    exact earlier_lintegral hh hst
  | succ k ih =>
    have hL : Measurable (fun p => W p * (f (front (k+1) p) * g (back (k+1) p))) :=
      hw.mul ((hf.comp (measurable_front _)).mul (hg.comp (measurable_back _)))
    have hR : Measurable
        (fun p => ∫⁻ q, W (splice (k+1) p q) * (f p * g q) ∂simplex μ l s) :=
      (show Measurable (fun a : Path X × Path X => W (splice (k+1) a.1 a.2) * (f a.1 * g a.2))
       from (hw.comp (measurable_splice _ measurable_fst measurable_snd)).mul
         ((hf.comp measurable_fst).mul (hg.comp measurable_snd))).lintegral_prod_right'
    rw [Nat.succ_add,simplex_step _ _ hL,simplex_step _ _ hR]
    apply lintegral_congr
    intro z
    simp only [front_push,back_push,splice,Positive.rest_push,Positive.push_zero]
    by_cases hs : s < z.1
    · exact ih (hf.comp (measurable_push (measurable_const (a:=z)) measurable_id))
        (hw.comp (measurable_push measurable_const measurable_id)) (h.push z) hs.le
    · simp [h.vanish (show z ∉ future s from hs)]

theorem concat_lintegral (hf : Measurable f) (hg : Measurable g)
    (h : Inside k (future s) f) (h' : Inside l (past s) g) (hst : s ≤ t) :
    (∫⁻ p, f (front k p) * g (back k p) ∂simplex μ (k+l) t) =
      (∫⁻ p, f p ∂simplex μ k t) * (∫⁻ q, g q ∂simplex μ l s) := by
  have he := splice_lintegral (μ:=μ) hf hg (W:=fun _ => 1) measurable_const h h' hst
  simpa only [one_mul,lintegral_const_mul _ hg,lintegral_mul_const _ hf] using he

end NonlinearEW.Ordered
