import NonlinearEW.HilbertMap

/-!
# Tightness in a separable Hilbert space

A bounded first moment by itself would only control balls. In infinite dimension
we also control the first moments of the errors of finite-rank projections,
uniformly over the noise rows. Intersecting closed sets at vanishing radii
produces a single compact set with the required probability bound.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {d : ℕ} {α : ℕ → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]
  {X : (n : ℕ) → Ω n → H}

lemma tight_of_compact_approx {E : Type*} [MetricSpace E] [MeasurableSpace E] [CompleteSpace E]
    {S : Set (Measure E)}
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∃ G K : Set E, IsClosed G ∧ IsCompact K ∧
        (∀ x ∈ G, ∃ y ∈ K, dist x y ≤ δ) ∧ (∀ μ ∈ S, μ Gᶜ ≤ ENNReal.ofReal ε)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨v,hv,hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose G K hG hK hc hm using fun i => h (u i) (hu i) (v i) (hv i)
  refine ⟨⋂ i, G i, TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter hG), ?_⟩
  · apply Metric.totallyBounded_iff.mpr
    intro r hr
    obtain ⟨i,hi⟩ := (ht.eventually_lt_const (half_pos hr)).exists
    obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp (hK i).totallyBounded _ (half_pos hr)
    refine ⟨T,hT,fun x hx => ?_⟩
    obtain ⟨y,hy,hxy⟩ := hc i x (mem_iInter.mp hx i)
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball.mpr
      ((dist_triangle x y z).trans_lt (by linarith [Metric.mem_ball.mp hyz]))⟩
  · intro μ hμ
    rw [compl_iInter]
    refine (measure_iUnion_le _).trans ((tsum_le_tsum fun i => ?_).trans hs.le)
    simpa only [ENNReal.ofReal_coe_nnreal] using hm i μ hμ

omit [SecondCountableTopology H] in
/-- A criterion for tightness that is convenient for variables on varying spaces. -/
lemma tight_of_projections (hm : ∀ n, Measurable (X n)) (hi : ∀ n, Integrable (X n) (P n))
    (hb : ∃ C : ℝ, ∀ n, (∫ ω, ‖X n ω‖ ∂P n) ≤ C)
    (hr : ∀ ε : ℝ, 0 < ε → ∃ (U : Submodule ℝ H) (_ : FiniteDimensional ℝ U), ∀ n,
      (∫ ω, ‖X n ω - U.starProjection (X n ω)‖ ∂P n) ≤ ε) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  obtain ⟨C,hC⟩ := hb
  have hnn : 0 ≤ C := (integral_nonneg (fun _ => norm_nonneg _)).trans (hC 0)
  refine tight_of_compact_approx ?_
  intro δ hδ ε hε
  let R := (C+1)/(ε/2)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨U,hU,hu⟩ := hr (δ*(ε/2)) (by positivity)
  let _ := FiniteDimensional.proper_real U
  let G := {x : H | ‖x‖ ≤ R} ∩ {x : H | ‖x - U.starProjection x‖ ≤ δ}
  have hG : IsClosed G := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_id.sub U.starProjection.continuous).norm continuous_const)
  refine ⟨G, U.subtypeL '' Metric.closedBall (0 : U) R, hG,
    (isCompact_closedBall _ _).image U.subtypeL.continuous, ?_, ?_⟩
  · intro x hx
    refine ⟨U.starProjection x, ⟨U.orthogonalProjectionOnto x, ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (U.norm_orthogonalProjectionOnto_apply_le x).trans hx.1
    · rw [dist_eq_norm]
      exact hx.2
  · rintro _ ⟨n,rfl⟩
    rw [Measure.map_apply (hm n) hG.measurableSet.compl, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    let A := {ω | R ≤ ‖X n ω‖}
    let B := {ω | δ ≤ ‖X n ω - U.starProjection (X n ω)‖}
    have hsub : X n ⁻¹' Gᶜ ⊆ A ∪ B := by
      intro ω hω
      change ¬ (‖X n ω‖ ≤ R ∧ ‖X n ω - U.starProjection (X n ω)‖ ≤ δ) at hω
      change R ≤ ‖X n ω‖ ∨ δ ≤ ‖X n ω - U.starProjection (X n ω)‖
      by_cases hx : ‖X n ω‖ ≤ R
      · exact Or.inr (le_of_not_ge (fun he => hω ⟨hx,he⟩))
      · exact Or.inl (le_of_not_ge hx)
    have hA : (P n).real A ≤ ε/2 := by
      apply le_of_mul_le_mul_left _ hR
      refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hi n).norm R).trans ((hC n).trans ?_)
      rw [show R * (ε/2) = C+1 from div_mul_cancel₀ _ (half_pos hε).ne']
      linarith
    have hB : (P n).real B ≤ ε/2 := by
      apply le_of_mul_le_mul_left _ hδ
      exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((hi n).sub (U.starProjection.integrable_comp (hi n))).norm δ).trans (hu n)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add hA hB).trans_eq (add_halves _)))

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
lemma finite_projections :
    ∃ (U : ℕ → Submodule ℝ H) (_ : ∀ i, FiniteDimensional ℝ (U i)), ∀ x : H,
      Tendsto (fun i => (U i).starProjection x) atTop (𝓝 x) := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq H
  let U (i : ℕ) := Submodule.span ℝ (s '' Iic i)
  have hU (i) : FiniteDimensional ℝ (U i) :=
    FiniteDimensional.span_of_finite ℝ ((finite_Iic i).image s)
  have hmono : Monotone U := fun i j hij =>
    Submodule.span_mono (image_mono (Iic_subset_Iic.mpr hij))
  refine ⟨U,hU,fun x => Submodule.starProjection_tendsto_self U hmono x ?_⟩
  have h : range s ⊆ (↑(⨆ i, U i) : Set H) := by
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨i, mem_Iic.mpr le_rfl, rfl⟩)
  intro y _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact closure_mono h (hs y)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma residual_bound (U : Submodule ℝ H) [FiniteDimensional ℝ U] (x : H) :
    ‖x - U.starProjection x‖ ≤ ‖x‖ := by
  rw [Submodule.starProjection_minimal]
  simpa only [Submodule.coe_zero, sub_zero] using
    (ciInf_le (f := fun y : U => ‖x - (y : H)‖)
      ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ 0)

omit [CompleteSpace H] in
lemma Input.exists_projection (F : Input d H) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Submodule ℝ H) (_ : FiniteDimensional ℝ U),
      Real.sqrt (∫ q, ‖F.val q - U.starProjection (F.val q)‖^2) +
        2 * ((∫ q, ‖F.val q - U.starProjection (F.val q)‖) * C) ≤ ε := by
  obtain ⟨U,hU,ht⟩ := finite_projections (H := H)
  let r (i : ℕ) (q : SpaceTime d) := ‖F.val q - (U i).starProjection (F.val q)‖
  have hm (i) : Measurable (r i) :=
    (F.meas.sub ((U i).starProjection.continuous.measurable.comp F.meas)).norm
  have hr (q) : Tendsto (fun i => r i q) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (tendsto_const_nhds (x := F.val q) |>.sub (ht (F.val q))).norm
  have h₁ : Tendsto (fun i => ∫ q, r i q) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure (SpaceTime d))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun q => ‖F.val q‖)
      (fun i => (hm i).aestronglyMeasurable) F.int.norm (fun i => ae_of_all _ fun q => ?_)
      (ae_of_all _ hr)
    simpa only [r, norm_norm] using (residual_bound (U i) (F.val q))
  have h₂ : Tendsto (fun i => ∫ q, (r i q)^2) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure (SpaceTime d))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun q => ‖F.val q‖^2)
      (fun i => ((hm i).pow_const (2:ℕ)).aestronglyMeasurable) F.sq
      (fun i => ae_of_all _ fun q => ?_) (ae_of_all _ fun q => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (residual_bound (U i) (F.val q)) 2
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using (hr q).pow 2
  have h := h₂.sqrt.add ((h₁.mul_const C).const_mul 2)
  simp only [Real.sqrt_zero,zero_mul,mul_zero,zero_add] at h
  obtain ⟨i,hi⟩ := (h.eventually_lt_const hε).exists
  exact ⟨U i,hU i,hi.le⟩

theorem tight (F : Input d H) (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    (hX : ∀ n, IsIntegral F (α n) (N n) (P n) (X n)) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  have hlim := (tendsto_const_nhds (x := (2:ℝ)) |>.sub ht).div (ht.sub_const 1) (by norm_num)
  obtain ⟨C,hC⟩ := hlim.bddAbove_range
  have hb (G : Input d H) (n : ℕ) {Y : Ω n → H}
      (hY : IsIntegral G (α n) (N n) (P n) Y) :
      (∫ ω, ‖Y ω‖ ∂P n) ≤ Real.sqrt (∫ q, ‖G.val q‖^2) + 2 * ((∫ q, ‖G.val q‖) * C) :=
    (hY.l1_le (hN n) (ha n) (h₂ n)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC (mem_range_self n))
        (integral_nonneg (fun _ => norm_nonneg _))) (by norm_num)))
  refine tight_of_projections (fun n => (hX n).meas) (fun n => (hX n).int)
    ⟨_,fun n => hb F n (hX n)⟩ ?_
  intro ε hε
  obtain ⟨U,hU,hu⟩ := F.exists_projection C hε
  let L := ContinuousLinearMap.id ℝ H - U.starProjection
  refine ⟨U,hU, fun n => ?_⟩
  exact (hb (F.map L) n ((hX n).map L (hN n) (ha n))).trans hu

end NonlinearEW.Hilbert
