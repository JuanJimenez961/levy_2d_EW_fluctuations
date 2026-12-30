import NonlinearEW.CutoffPicard

/-!
# Predictability and uniqueness of the cutoff fields

The strict past gives predictable versions for the entire Picard iteration
and its limit. All these versions agree with the original fields outside a
single null set. The weighted norm also gives pointwise uniqueness of
solutions defined by completed compensated integration.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}


namespace Cutoff
open StablePAM.CompensatedCompletion
variable {F G : Input}

/-- A field on configurations reads only the points in the strict positive
past, whenever the configuration is finite on the chosen finite pieces. -/
def History (α : ℝ) (F : Input) : Prop :=
  ∀ n : Env, (∀ j, n (finPart (intensity 2 α) j) ≠ ∞) →
    ∀ (t : ℝ≥0) (q : SpaceTime 2), q.1 ≤ t → F q (strictPast t n) = F q n

lemma history_initial (m : Profile) : History α (initial m) := fun _ _ _ _ _ => rfl

lemma History.add (hF : History α F) (hG : History α G) : History α (F+G) := by
  intro n hn t q hq
  simp only [Pi.add_apply,hF n hn t q hq,hG n hn t q hq]

lemma History.raw (hF : History α F) : History α (rawK α β b L F) := by
  intro n hn t q hq
  have hs : ∀ j, strictPast t n (finPart (intensity 2 α) j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (hn j) (Measure.restrict_le_self _)
  let H := fieldLink (weight β b L) 0 q F
  have he (u : Atom (Space 2)) : H u (strictPast t n) = H u n := by
    by_cases hu : u.1 < q.1
    · simp only [H,fieldLink,hF n hn t (u.1,u.2.1) (hu.le.trans hq)]
    · simp [H,fieldLink,link,hu]
  have hz (u : Atom (Space 2)) (hu : u ∉ {z : Atom (Space 2) | 0 < z.1 ∧ z.1 < t}) :
      H u n = 0 := by
    have h : ¬(0 < u.1 ∧ u.1 < q.1) := fun e => hu ⟨e.1,e.2.trans_le hq⟩
    simp [H,fieldLink,link,h]
  rw [rawK,rawK,finitize_apply_of_ne_top _ hn,finitize_apply_of_ne_top _ hs]
  change compInt H _ (strictPast t n) = compInt H _ n
  unfold compInt
  simp_rw [he]
  rw [strictPast,setIntegral_eq_integral_of_forall_compl_eq_zero hz]

lemma History.K (hF : History α F) : History α (K α β b L F) := by
  intro n hn t q hq
  simp only [Cutoff.K,hF.raw n hn t q hq]

lemma history_picard (m : Profile) (k : ℕ) : History α (picard m α β b L k) := by
  induction k with
  | zero => exact history_initial m
  | succ k ih => exact (history_initial m).add ih.K

lemma history_field (m : Profile) : History α (field m α β b L) := by
  intro n hn t q hq
  have hs : ∀ j, strictPast t n (finPart (intensity 2 α) j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (hn j) (Measure.restrict_le_self _)
  simp only [field,profileVersion,finitize_apply_of_ne_top _ hs,finitize_apply_of_ne_top _ hn]
  apply congrArg ENNReal.toReal
  unfold sol
  exact congrArg (_ * ·) (tsum_congr fun k =>
    chain_strictPast heat _ m.val t n k q hq)

lemma history_solution (m : Profile) : History α (solution m α β b L) := by
  unfold solution
  split
  · intro n hn t q hq
    simp only [limitField,history_field m n hn t q hq]
  · exact history_field m

omit [IsSFiniteKernel N] in
theorem predictable_picard (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α)) :
    (∀ k, Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance]
      (fun v : (ℝ≥0 × Ω) × Space 2 =>
        picard m α β b L k (v.1.1,v.2) (strictPast v.1.1 (N v.1.2)))) ∧
    Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance]
      (fun v : (ℝ≥0 × Ω) × Space 2 =>
        solution m α β b L (v.1.1,v.2) (strictPast v.1.1 (N v.1.2))) ∧
    (∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (x : Space 2),
      (∀ k, picard m α β b L k (t,x) (strictPast t (N ω)) = picard m α β b L k (t,x) (N ω)) ∧
      solution m α β b L (t,x) (strictPast t (N ω)) = solution m α β b L (t,x) (N ω)) := by
  refine ⟨fun k => strict_meas (causal_picard m k).meas, strict_meas (causal_solution m).meas, ?_⟩
  have hfin : ∀ᵐ ω ∂P, ∀ j, N ω (finPart (intensity 2 α) j) ≠ ∞ :=
    ae_all_iff.mpr fun j => (ae_count_lt_top hN (measurableSet_finPart _ _)
      (measure_finPart_ne_top _ _)).mono fun _ h => h.ne
  filter_upwards [hfin] with ω hw
  exact fun t x => ⟨fun k => history_picard m k _ hw t (t,x) le_rfl,
    history_solution m _ hw t (t,x) le_rfl⟩

/-- Uniqueness in the class with finite weighted norm, for the completed
integral at any lower cutoff, including zero. -/
theorem solution_unique (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L) (hb : 0 ≤ b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (hT : 0 ≤ T)
    (hF : Causal F) (hf : weighted N P p (tilt α β L p) T F ≠ ∞)
    (he : ∀ q : SpaceTime 2, 0 < q.1 → q.1 ≤ T →
      IsCompensatedLpIntegral N P (intensity 2 α) p
        (fieldLink (weight β b L) 0 q F) (fun ω => F q (N ω) - m.real q))
    (q : SpaceTime 2) (hq : 0 < q.1) (ht : q.1 ≤ T) :
    sample N F q =ᵐ[P] sample N (solution m α β b L) q := by
  let U := solution m α β b L
  let J := K α β b L
  let r := tilt α β L p
  have hr : 0 ≤ r := (tilt_pos hα hβ hL.le hp hp2).le
  have hu := solution_finite m hN hα hβ hL hb hbL hp hp2 hr T
  have hp₀ := zero_lt_one.trans (hα.trans hp)
  have h (u : SpaceTime 2) (hu₁ : 0 < u.1) (htu : u.1 ≤ T) :
      sample N (F - U) u =ᵐ[P] sample N (J F - J U) u := by
    have hv := IsCompensatedLpIntegral.ae_unique hp₀ hp₀ (he u hu₁ htu)
      (K_integral hN hα hβ hL hb hbL hp hp2 hr hT hF hf u hu₁ htu)
    filter_upwards [hv,solution_fixed m hN hα (hp.trans hp2) hβ hL hb hbL u hu₁] with ω hw hω
    change F u (N ω) - m.real u = J F u (N ω) at hw
    change U u (N ω) = m.real u + J U u (N ω) at hω
    change F u (N ω) - U u (N ω) = J F u (N ω) - J U u (N ω)
    rw [hω,← hw,sub_add_eq_sub_sub]
  have hx := (weighted_congr p r h).le.trans
    (K_sub_half hN hα hβ hL hb hbL hp hp2 hT hF hf (causal_solution m) hu)
  refine ae_of_weighted_zero (r:=r) hp₀ ?_ q hq ht
  by_contra hn
  have hfin : weighted N P p r T (F - U) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hu⟩) (weighted_sub (hα.trans hp))
  have hlt := ENNReal.mul_lt_mul_left hn hfin (show ENNReal.ofReal (1/2) < 1 by
    rw [ENNReal.ofReal_lt_one]
    norm_num)
  rw [one_mul] at hlt
  exact hlt.not_ge hx

end Cutoff
end NonlinearEW.White
