import NonlinearEW.OrderedInterval

/-!
# Mixed differences of the positive solution and a test functional

The mixed moment is set to zero off the strictly ordered times. This
permits integration against the unrestricted product law with no change
of variables or factorial. All bounds are pointwise in the ordered row.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}

section
variable {X : Type} [MeasurableSpace X]

lemma D_diff (J : Finset ℕ) (H : Env X → ℝ) (p : Path X) (m : Env X) (z : Atom X) :
    diff z (D H J p) m = D (diff z H) J p m := by
  simp only [diff,D,NonlinearEW.Positive.delta,add_assoc,add_comm (Measure.dirac z),
    mul_sub,Finset.sum_sub_distrib]

lemma D_invariant {H : Env X → ℝ} (J : Finset ℕ) (p : Path X) (z : Atom X)
    (h : ∀ m, H (m + Measure.dirac z) = H m) (m : Env X) :
    D H J p (m + Measure.dirac z) = D H J p m := by
  have he (J) : m + Measure.dirac z + additions p J = m + additions p J + Measure.dirac z := by
    ac_rfl
  simp only [D,NonlinearEW.Positive.delta,he,h]

lemma measurable_D_param {A : Type*} [MeasurableSpace A] {f : A → Env X → ℝ}
    {p : A → Path X} {m : A → Env X}
    (hf : Measurable (uncurry f)) (hp : Measurable p) (hm : Measurable m) (J : Finset ℕ) :
    Measurable (fun a => D (f a) J (p a) (m a)) := by
  unfold D NonlinearEW.Positive.delta
  exact Finset.measurable_sum _ fun U _ => measurable_const.mul
    (hf.comp (measurable_id.prodMk (hm.add ((measurable_additions U).comp hp))))

lemma measurable_between {A : Type*} [MeasurableSpace A] {t : A → ℝ} {p : A → Path X}
    (s : ℝ) (n : ℕ) (ht : Measurable t) (hp : Measurable p) :
    MeasurableSet {a | between s n (t a) (p a)} := by
  induction n generalizing p t with
  | zero => simp [between]
  | succ n ih =>
    have h := ((measurable_pi_apply 0).comp hp).fst
    exact ((measurableSet_lt measurable_const h).inter (measurableSet_lt h ht)).inter
      (ih h (measurable_rest.comp hp))

end

attribute [local irreducible] D profileVersion sol
def response (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω)
    (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (c : ℝ) (H : Env (Fin d → ℝ) → ℝ) (n : ℕ) (q : ℝ × (Fin d → ℝ))
    (p : Path (Fin d → ℝ)) : ℝ := by
  classical
  exact if between s n q.1 p then
    ∫ ω, D (profileVersion α w s g c q) (range n) p (N ω) * D H (range n) p (N ω) ∂P
    else 0

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma response_on (q : ℝ × (Fin d → ℝ)) (hp : between s n q.1 p) :
    response N P α w s g c H n q p =
      ∫ ω, D (profileVersion α w s g c q) (range n) p (N ω) * D H (range n) p (N ω) ∂P :=
  ite_eq_left hp

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma response_off (q : ℝ × (Fin d → ℝ)) (hp : ¬between s n q.1 p) :
    response N P α w s g c H n q p = 0 := ite_eq_right hp

omit [IsSFiniteKernel N] in
lemma HeatData.measurable_response (h : HeatData α w s g c)
    {A : Type*} [MeasurableSpace A] {q : A → ℝ × (Fin d → ℝ)}
    {p : A → Path (Fin d → ℝ)} {H : A → Env (Fin d → ℝ) → ℝ}
    (n : ℕ) (hq : Measurable q) (hp : Measurable p) (hh : Measurable (uncurry H)) :
    Measurable fun a => response N P α w s g c (H a) n (q a) (p a) := by
  have hU := measurable_profileVersion α h.meas s c h.harmonic.measurable
  have h₁ : Measurable (uncurry fun u : A × Ω => profileVersion α w s g c (q u.1)) :=
    hU.comp ((hq.comp measurable_fst.fst).prodMk measurable_snd)
  have h₂ : Measurable (uncurry fun u : A × Ω => H u.1) :=
    hh.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm := (measurable_D_param h₁ (hp.comp measurable_fst) (N.measurable.comp measurable_snd)
    (range n)).mul (measurable_D_param h₂ (hp.comp measurable_fst)
      (N.measurable.comp measurable_snd) (range n))
  classical
  exact Measurable.ite (measurable_between s n hq.fst hp)
    (hm.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable measurable_const

lemma coefficient_all (m : Env (Fin d → ℝ)) (q : ℝ × (Fin d → ℝ)) :
    coefficient heat w s g c m n q p (range n) =
      visits heat w s g c m n q p * sizes w p (range n) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have hs : range (n+1) = insert 0 (shift (range n)) := split_range n
    have he : sizes w p (range (n+1)) =
        sizes w (rest p) (range n) * w (p 0).2.2 := Finset.prod_range_succ' _ _
    rw [he,hs,coefficient_keep,ih,visits]
    ring

lemma HeatData.D_mean (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (q : ℝ × (Fin d → ℝ))
    (hq : s ≤ q.1) (hp : between s n q.1 p) :
    (∫⁻ ω, ‖D (profileVersion α w s g c q) (range n) p (N ω)‖ₑ ∂P) =
      heatProduct w s g n q p := by
  have hd := D_profile hN h.meas h.harmonic h.nonneg h.mass h.weight_finite h.finite q hq hp
  have hm := coefficient_meas (N:=N) (p:=p) (n:=n) (s:=s) (c:=c) h.meas h.harmonic.measurable
    q (range n)
  have he : (∫⁻ ω, coefficient heat w s g c (N ω) n q p (range n) ∂P) =
      heatProduct w s g n q p := by
    simp_rw [coefficient_all]
    rw [lintegral_mul_const _ (visits_measurable measurable_heat h.meas h.harmonic.measurable _ _ _ _ _),
      mean_visits hN isTransitionDensity_heat h.meas h.harmonic h.nonneg h.mass q hq hp,
      heatProduct_eq q hp]
  have hf := heatProduct_finite h.weight_finite h.finite q hq hp
  refine Eq.trans (lintegral_congr_ae ?_) he
  filter_upwards [hd,ae_lt_top hm (he.trans_ne hf)] with ω hw hω
  rw [hw (range n) Finset.Subset.rfl,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hω.ne]

lemma HeatData.D_integrable (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (q : ℝ × (Fin d → ℝ))
    (hq : s ≤ q.1) (hp : between s n q.1 p) :
    Integrable (fun ω => D (profileVersion α w s g c q) (range n) p (N ω)) P := by
  have hm : Measurable (profileVersion α w s g c q) :=
    (measurable_profileVersion α h.meas s c h.harmonic.measurable).comp
      (measurable_const.prodMk measurable_id)
  exact ⟨((measurable_D hm _).comp (measurable_const.prodMk N.measurable)).aestronglyMeasurable,
    (h.D_mean hN q hq hp).trans_lt (heatProduct_finite h.weight_finite h.finite q hq hp).lt_top⟩

theorem HeatData.D_latest (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) {z : Atom (Fin d → ℝ)} (q : ℝ × (Fin d → ℝ))
    (hz : s < z.1) (ht : z.1 < q.1) (hp : between s n z.1 p) :
    ∀ᵐ ω ∂P, D (profileVersion α w s g c q) (range (n+1)) (push z p) (N ω) =
      (w z.2.2).toReal * D (profileVersion α w s g c (z.1,z.2.1)) (range n) p (N ω) *
        profileVersion α w z.1 (kprof heat z.1 z.2.1) c q (N ω) := by
  have hp' : between s (n+1) q.1 (push z p) := ⟨⟨hz,ht⟩,hp⟩
  have hd₁ := D_profile hN h.meas h.harmonic h.nonneg h.mass h.weight_finite h.finite
    q (hz.trans ht).le hp'
  have hd₂ := D_profile hN h.meas h.harmonic h.nonneg h.mass h.weight_finite h.finite
    (z.1,z.2.1) hz.le hp
  filter_upwards [hd₁,hd₂,ae_finitize_eq hN]
    with ω h₁ h₂ he
  have hs : range (n+1) = insert 0 (shift (range n)) := split_range n
  rw [h₁ _ Finset.Subset.rfl,h₂ _ Finset.Subset.rfl,hs,coefficient_keep,
    NonlinearEW.Positive.push_zero,NonlinearEW.Positive.rest_push,ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp only [profileVersion,he]

lemma heatProduct_off (q : ℝ × (Fin d → ℝ)) (hp : ¬between s n q.1 p) :
    heatProduct w s g n q p = 0 := by
  induction n generalizing q p with
  | zero => exact (hp trivial).elim
  | succ n ih =>
    rw [heatProduct]
    by_cases hz : s < (p 0).1 ∧ (p 0).1 < q.1
    · rw [ih _ (show ¬ between s n (p 0).1 (rest p) from fun h => hp ⟨hz,h⟩),mul_zero]
    · simp [link,hz]

theorem HeatData.response_bound (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hB : ∀ m, |H m| ≤ B)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (p : Path (Fin d → ℝ)) :
    ‖response N P α w s g c H n q p‖ₑ ≤
      ENNReal.ofReal (2^n * B) * heatProduct w s g n q p := by
  by_cases hp : between s n q.1 p
  · rw [response_on _ hp,← h.D_mean hN q hq hp,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine eNorm_integral_le_lintegral_eNorm _ |>.trans (lintegral_mono ?_)
    intro ω
    dsimp only
    have hb := D_bound hB (range n) p (N ω)
    rw [card_range] at hb
    rw [eNorm_mul,mul_comm,Real.eNorm_eq_ofReal_abs (D H _ _ _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hb) le_rfl
  · rw [response_off _ hp,eNorm_zero]
    exact zero_le

end NonlinearEW.Ordered
