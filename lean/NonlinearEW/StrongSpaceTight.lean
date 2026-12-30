import NonlinearEW.StrongSpaceVariance
import NonlinearEW.HilbertSlutsky

/-!
# A tightness criterion with a vanishing first-moment error
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace



open NonlinearEW.Hilbert
open scoped Pointwise
variable {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X Y : (n : ℕ) → Ω n → H}

lemma tight_law {B : Type*} [MeasurableSpace B] {Q : Measure B} [IsProbabilityMeasure Q]
    {Z : B → H} (ht : TendstoInDistribution X atTop Z P Q) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  have h := ht.tendsto.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  refine (isTightMeasureSet_of_isCompact_closure h).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_range_self n,rfl⟩

lemma tight_zero (hx : ∀ n, Measurable (X n))
    (h : Tendsto (fun n => eLpNorm (X n) 1 (P n)) atTop (𝓝 0)) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  have ht : TendstoInDistribution (fun _ _ => (0:H)) atTop id P
      (Measure.dirac (0:H)) := by
    refine ⟨fun _ => measurable_const.aemeasurable,measurable_id.aemeasurable,?_⟩
    simp only [Measure.map_const,measure_univ,one_smul,Measure.map_id]
    exact tendsto_const_nhds
  apply tight_law (Hilbert.slutsky ht hx ?_)
  simpa using vanishes_of_mean hx h

omit [CompleteSpace H] [∀ n, IsProbabilityMeasure (P n)] in
lemma tight_transfer (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (h₁ : IsTightMeasureSet (range fun n => (P n).map (Y n)))
    (h₂ : IsTightMeasureSet (range fun n => (P n).map (X n - Y n))) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at *
  intro ε hε
  obtain ⟨A,hA,ha⟩ := h₁ _ (ENNReal.half_pos hε.ne')
  obtain ⟨B,hB,hb⟩ := h₂ _ (ENNReal.half_pos hε.ne')
  refine ⟨A+B,hA.add hB,?_⟩
  rintro _ ⟨n,rfl⟩
  have hA' := ha _ (mem_range_self n)
  have hB' := hb _ (mem_range_self n)
  rw [Measure.map_apply (hy n) hA.measurableSet.compl] at hA'
  rw [Measure.map_apply ((hx n).sub (hy n)) hB.measurableSet.compl] at hB'
  rw [Measure.map_apply (hx n) (hA.add hB).measurableSet.compl]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hA' hB').trans_eq (ENNReal.add_halves _)))
  intro ω hω
  by_cases h : Y n ω ∈ A
  · right
    exact fun hv => hω ⟨_,h,_,hv,add_sub_cancel _ _⟩
  · exact Or.inl h

variable [InnerProductSpace ℝ H] {d : ℕ} {F : Input d H} {C : ℝ≥0∞}

theorem tight_dominated (hc : C ≠ ∞) (h : ∀ n, Dominated (P n) F (X n) C) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  have hm (n : ℕ) := (h n).mean hc (ContinuousLinearMap.id ℝ H)
  refine tight_of_projections (fun n => (h n).meas) (fun n => (hm n).1)
    ⟨_,fun n => (hm n).2⟩ ?_
  intro ε hε
  have hp := Real.sqrt_nonneg C.toReal
  obtain ⟨U,hU,hu⟩ := F.exists_projection 0 (show 0 < ε/(Real.sqrt C.toReal+1) by positivity)
  simp only [mul_zero,add_zero] at hu
  refine ⟨U,hU,fun n => ((h n).mean hc (ContinuousLinearMap.id ℝ H - U.starProjection)).2.trans ?_⟩
  refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp hu)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)



theorem tight_with_errors (hx : ∀ n, Measurable (X n)) (hc : C ≠ ∞)
    {E : ℕ → ℝ≥0∞} (he : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ Y : Ω n → H, Dominated (P n) F Y C ∧
      eLpNorm (X n - Y) 1 (P n) ≤ E n) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have hy (n : ℕ) : ∃ Y : Ω n → H, Dominated (P n) F Y C ∧
      (k ≤ n → eLpNorm (X n - Y) 1 (P n) ≤ E n) := by
    by_cases hn : k ≤ n
    · obtain ⟨Y,hY,he'⟩ := hk n hn
      exact ⟨Y,hY,fun _ => he'⟩
    · exact ⟨_,Dominated.zero _ _ _,fun h => (hn h).elim⟩
  choose Y hY hXY using hy
  refine tight_transfer hx (fun n => (hY n).meas) (tight_dominated hc hY)
    (tight_zero (fun n => (hx n).sub (hY n).meas) ?_)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun _ => bot_le)) ((eventually_ge_atTop k).mono hXY)


end NonlinearEW.StrongSpace
