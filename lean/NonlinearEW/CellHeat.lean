import NonlinearEW.CellBoxes

/-!
# Positive rectangle approximations of the heat link

The time inequalities are strict. At zero time gap the approximants and
the kernel vanish regardless of the spatial coordinates.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open scoped Classical
open TopologicalSpace

def stepHeat (q p : Base) : ℝ≥0∞ :=
  if 0 < p.1 ∧ p.1 < q.1 then heat (q.1-p.1) q.2 p.2 else 0

lemma stepHeat_link (q : Base) (p : Point) (w : ℝ → ℝ≥0∞) :
    stepHeat q (loc p) * w p.2.2 = link heat w 0 q p := by
  unfold stepHeat link loc
  dsimp
  split <;> simp [mul_comm]

private lemma heat_cont {q p : Base} (ht : p.1 < q.1) :
    ContinuousAt (fun z : Base × Base => heat (z.1.1-z.2.1) z.1.2 z.2.2) (q,p) := by
  have h : 0 < q.1-p.1 := sub_pos.mpr ht
  have h1 : 2 * Real.pi * (q.1-p.1) ≠ 0 := by positivity
  have h2 : 2 * (q.1-p.1) ≠ 0 := by positivity
  simp_rw [heat_eq]
  apply ENNReal.continuous_ofReal.continuousAt.comp
  fun_prop (disch := first | exact Real.sqrt_ne_zero'.mpr (by dsimp; positivity)
                            | exact h1 | exact h2 | positivity)

lemma stepHeat_open {q p : Base} {c : ℝ≥0∞} (h : c < stepHeat q p) :
    {z : Base × Base | c < stepHeat z.1 z.2} ∈ 𝓝 (q,p) := by
  unfold stepHeat at h
  split at h
  · rename_i ht
    have ht1 : Continuous (fun z : Base × Base => z.2.1) := by fun_prop
    have ht2 : Continuous (fun z : Base × Base => z.1.1 - z.2.1) := by fun_prop
    filter_upwards [(heat_cont ht.2).eventually (lt_mem_nhds h),
      (ht1.tendsto (q,p)).eventually (lt_mem_nhds ht.1),
      (ht2.tendsto (q,p)).eventually (lt_mem_nhds (sub_pos.mpr ht.2))] with z hz hz1 hz2
    simp only [stepHeat, ite_eq_left (show 0 < z.2.1 ∧ z.2.1 < z.1.1 from
      ⟨hz1, sub_pos.mp hz2⟩)]
    exact hz
  · exact (not_lt_of_ge bot_le h).elim

abbrev Window := ↥(countableBasis Base)
abbrev Code := Window × Window × ℚ

lemma finite_window (q : Base) {S : Set Base} (hS : S ∈ 𝓝 q) :
    ∃ A : Window, q ∈ A.val ∧ A.val ⊆ S ∧ volume A.val ≠ ∞ := by
  obtain ⟨K,hk,hi,_⟩ := exists_compact_subset isOpen_univ (mem_univ q)
  obtain ⟨A,ha,hq,hs⟩ := (isBasis_countableBasis Base).mem_nhds_iff.mp
    (inter_mem hS (mem_interior_iff_mem_nhds.mp hi))
  exact ⟨⟨A,ha⟩, hq, subset_trans hs inter_subset_left,ne_top_of_le_ne_top hk.measure_lt_top.ne
    (measure_mono (hs.trans inter_subset_right))⟩

def emptyPatch : Patch where
  A := ∅
  B := ∅
  c := 0
  ma := MeasurableSet.empty
  mb := MeasurableSet.empty
  fa := by simp
  fb := by simp
  fc := ENNReal.zero_ne_top

def patch (x : Code) : Patch :=
  if h : volume x.1.val ≠ ∞ ∧ volume x.2.1.val ≠ ∞ ∧
    ∀ q ∈ x.1.val, ∀ p ∈ x.2.1.val, ((x.2.2:ℝ).toNNReal : ℝ≥0∞) ≤ stepHeat q p then
      ⟨x.1.val, x.2.1.val, (x.2.2:ℝ).toNNReal,
       ((isBasis_countableBasis _).isOpen x.1.property).measurableSet,
       ((isBasis_countableBasis _).isOpen x.2.1.property).measurableSet,
       h.1,h.2.1,ENNReal.coe_ne_top⟩
  else emptyPatch

def tile (k : ℕ) := (((Encodable.decode k : Option Code)).map patch).getD emptyPatch

def kernel (k : ℕ) := upper ((Finset.range k).image tile)

lemma kernel_step (k : ℕ) : StepKernel (kernel k) := upper_step _

lemma kernel_mono : Monotone kernel :=
  fun _ _ h _ _ => Finset.sup_mono (Finset.image_subset_image (Finset.range_mono h))

lemma tile_le (k : ℕ) (q p : Base) : (tile k).value q p ≤ stepHeat q p := by
  unfold tile
  cases (Encodable.decode k : Option Code) with
  | none => simp [emptyPatch,Patch.value,rectangle]
  | some x =>
    simp only [Option.map_some,Option.getD_some,patch]
    split
    · rename_i h
      simp only [Patch.value,rectangle]
      split
      · rename_i h'
        exact h.2.2 q h'.1 p h'.2
      exact bot_le
    · simp [emptyPatch,Patch.value,rectangle]

lemma kernel_le (k : ℕ) (q p : Base) : kernel k q p ≤ stepHeat q p := by
  unfold kernel upper
  refine Finset.sup_le ?_
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  exact tile_le _ _ _

theorem kernel_sup (q p : Base) : ⨆ k, kernel k q p = stepHeat q p := by
  apply le_antisymm (iSup_le fun k => kernel_le k q p)
  apply le_of_forall_lt
  intro c h
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  obtain ⟨S,hs,T,ht,hst⟩ := mem_nhds_prod_iff.mp (stepHeat_open hr')
  obtain ⟨A,ha,hA,fa⟩ := finite_window q hs
  obtain ⟨B,hb,hB,fb⟩ := finite_window p ht
  let x : Code := (A,B,r)
  have hv : ∀ q' ∈ A.val, ∀ p' ∈ B.val, ((r:ℝ).toNNReal : ℝ≥0∞) ≤ stepHeat q' p' :=
    fun _ hq _ hp => le_of_lt (hst (show (_,_) ∈ S ×ˢ T from ⟨hA hq,hB hp⟩))
  let k := Encodable.encode x
  have he : (tile k).value q p = ((r:ℝ).toNNReal : ℝ≥0∞) := by
    simp only [tile,k, Encodable.encodek,Option.map_some,Option.getD_some,x,patch,
      dite_eq_left (show _ from And.intro fa (And.intro fb hv)),Patch.value,rectangle,
      ite_eq_left (And.intro ha hb)]
  rw [← he] at hr
  apply hr.trans_le
  exact le_iSup_of_le (k+1) (Finset.le_sup
    (f := fun z : Patch => z.value q p)
    (Finset.mem_image_of_mem tile (Finset.mem_range.mpr (Nat.lt_succ_self k))))

end NonlinearEW.Cells
