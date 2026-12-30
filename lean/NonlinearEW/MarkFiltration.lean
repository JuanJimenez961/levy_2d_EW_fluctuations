import NonlinearEW.PAMObservable

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-! The inverse levels and the restriction identities are from
Juan Jimenez, StablePAM.Solution.General.  We use one filtration for
all spatial points and all bounded profiles. -/

abbrev Env := Measure (Atom (Space 2))

def above (a : ℝ) (n : Env) : Env :=
  n.restrict (markSet (Ioi a))

@[instance_reducible] def markInfo (N : Kernel Ω (Atom (Space 2))) (a : ℝ) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet s ∧ ∃ D : Set Env, ∀ ω, ω ∈ s ↔ above a (N ω) ∈ D
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro _ ⟨hs,D,hD⟩
    exact ⟨hs.compl, Dᶜ, fun ω => not_congr (hD ω)⟩
  measurableSet_iUnion := by
    intro s hs
    choose D hD using fun i => (hs i).2
    exact ⟨MeasurableSet.iUnion (fun i => (hs i).1), ⋃ i, D i,
      fun ω => by simp only [mem_iUnion, hD]⟩

def marks (N : Kernel Ω (Atom (Space 2))) : Filtration ℕ (‹MeasurableSpace Ω›) where
  seq k := markInfo N (invLevel k)
  le' _ := fun _ h => h.1
  mono' := by
    intro i j hij s hs
    obtain ⟨hm,D,hD⟩ := hs
    have hji : invLevel j ≤ invLevel i := antitone_nat_of_succ_le invLevel_anti hij
    refine ⟨hm, above (invLevel i) ⁻¹' D, fun ω => ?_⟩
    rw [hD, mem_preimage]
    unfold above
    rw [Measure.restrict_restrict (measurableSet_markSet measurableSet_Ioi),
      inter_eq_left.mpr (fun p hp => hji.trans_lt hp)]

namespace Profile

variable (m : Profile)

theorem above_eq (α β a : ℝ) (n : Env) (q : SpaceTime 2) :
    m.top α β a n q = sol heat (weightAll β) 0 m.val (massTop α β a) (above a n) q := by
  unfold above
  rw [← sol_indicator heat (weightAll β) 0 m.val measurableSet_Ioi]
  rfl

def step (N : Kernel Ω (Atom (Space 2))) (α β : ℝ) (q : SpaceTime 2)
    (k : ℕ) (ω : Ω) : ℝ := (m.top α β (invLevel k) (N ω) q).toReal

theorem top_at (q : SpaceTime 2) :
    Measurable fun ω : Ω => m.top α β a (N ω) q := by
  have he := (m.top_meas (N := N) (α := α) (β := β) (a := a)).comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q, ω))
  exact he

theorem adapted (N : Kernel Ω (Atom (Space 2))) [IsSFiniteKernel N] (α β : ℝ)
    (q : SpaceTime 2) : StronglyAdapted (marks N) (m.step N α β q) := by
  intro k
  apply Measurable.stronglyMeasurable
  intro s hs
  refine ⟨(m.top_at (N := N) (α := α) (β := β) (a := invLevel k) q).ennreal_toReal hs,
    {n | (sol heat (weightAll β) 0 m.val (massTop α β (invLevel k)) n q).toReal ∈ s}, ?_⟩
  intro ω
  simp only [mem_preimage, step, above_eq, mem_ofPred_eq]

end Profile

end White
end NonlinearEW
