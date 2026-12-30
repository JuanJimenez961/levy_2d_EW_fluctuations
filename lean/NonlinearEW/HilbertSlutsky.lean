import NonlinearEW.HilbertClosed

/-!
# Slutsky's theorem for varying probability spaces

The convergence-in-probability condition uses all zero neighborhoods.
For countable products of normed spaces it follows from coordinatewise
first moments, without a uniform estimate across the coordinates.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Hilbert

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

def Vanishes {E : Type*} [Zero E] [TopologicalSpace E]
    (P : (n : ℕ) → Measure (Ω n)) (D : (n : ℕ) → Ω n → E) : Prop :=
  ∀ V ∈ 𝓝 (0:E), Tendsto (fun n => P n {ω | D n ω ∉ V}) atTop (𝓝 0)

omit [∀ n, IsProbabilityMeasure (P n)] in
lemma vanishes_of_mean {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {D : (n : ℕ) → Ω n → E}
    (hm : ∀ n, Measurable (D n))
    (h : Tendsto (fun n => eLpNorm (D n) 1 (P n)) atTop (𝓝 0)) : Vanishes P D := by
  intro V hV
  obtain ⟨ε,hε,hg⟩ := Metric.mem_nhds_iff.mp hV
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  have ht := ENNReal.Tendsto.div_const h (Or.inr hε')
  rw [ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => ?_)
  rw [eLpNorm_one_eq_lintegral_eNorm (hm n).aestronglyMeasurable]
  apply le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    (hm n).eNorm.aemeasurable hε' ENNReal.ofReal_ne_top)
  intro ω hω
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ofReal_norm (D n ω))
  by_contra! h'
  exact hω (hg (by simpa [Metric.mem_ball] using h'))

omit [∀ n, IsProbabilityMeasure (P n)] in
lemma vanishes_pi {ι : Type*} {E : ι → Type*} [∀ i, Zero (E i)] [∀ i, TopologicalSpace (E i)]
    {D : (n : ℕ) → Ω n → ∀ i, E i} (h : ∀ i, Vanishes P (fun n ω => D n ω i)) :
    Vanishes P D := by
  intro V hV
  rw [nhds_pi] at hV
  obtain ⟨I,W,hW,hI⟩ := Filter.mem_pi'.mp hV
  let B := fun i n => {ω | D n ω i ∉ W i}
  have ht := tendsto_finsetSum (f:=fun i n => P n (B i n)) (a:=fun _ => 0) I
    (fun i _ => h i _ (hW i))
  rw [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_biUnion_finset_le I (fun i => B i n))
  intro ω hω
  by_contra h'
  refine hω (hI (fun i hi => ?_))
  by_contra h''
  exact h' (mem_iUnion₂.mpr ⟨i,hi,h''⟩)

section Group

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G]
  [FirstCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G] [HasOuterApproxClosed G]
  {ν : Measure G} [IsProbabilityMeasure ν]
  {X Y : (n : ℕ) → Ω n → G}

/-- Portmanteau proof for a triangular array. -/
theorem slutsky (hX : TendstoInDistribution X atTop id P ν) (hY : ∀ n, Measurable (Y n))
    (h : Vanishes P (fun n ω => Y n ω - X n ω)) :
    TendstoInDistribution Y atTop id P ν := by
  refine ⟨fun n => (hY n).aemeasurable,measurable_id.aemeasurable,?_⟩
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  obtain ⟨V,hV⟩ := (𝓝 (0:G)).exists_antitone_basis
  let A := fun k => interior {x | ∀ z ∈ V k, x+z ∈ U}
  have ha : Monotone A := fun _ _ hk => interior_mono (fun _ hx z hz =>
    hx z (hV.antitone hk hz))
  have hsub : U ⊆ ⋃ k, A k := by
    intro x hx
    have ht := (continuous_fst.add continuous_snd (X:=G × G)).continuousAt
      (x:=(x,0)) (hU.mem_nhds (by simpa using hx))
    obtain ⟨a,ha',b,hb,hc⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨k,hk⟩ := hV.mem_iff.mp hb
    exact mem_iUnion.mpr ⟨k,mem_interior_iff_mem_nhds.mpr (mem_of_superset ha'
      fun y hy z hz => hc (a:=(y,z)) ⟨hy,hk hz⟩)⟩
  simp only [ProbabilityMeasure.coe_mk,Measure.map_id]
  refine (measure_mono hsub).trans ?_
  rw [ha.measure_iUnion]
  refine iSup_le fun k => ?_
  have hlow := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hX.tendsto
    (G:=A k) isOpen_interior
  simp only [ProbabilityMeasure.coe_mk,Measure.map_id] at hlow
  apply hlow.trans
  conv => rhs; rw [← ENNReal.liminf_add_of_right_tendsto_zero (h _ (hV.mem k))]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply,Measure.map_apply_of_aemeasurable
    (hX.forall_aemeasurable n) (show MeasurableSet (A k) from isOpen_interior.measurableSet),Measure.map_apply (hY n)
      hU.measurableSet]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hz : Y n ω - X n ω ∈ V k
  · exact Or.inl (by simpa [add_comm] using interior_subset hω _ hz)
  · exact Or.inr hz

end Group
end NonlinearEW.Hilbert
