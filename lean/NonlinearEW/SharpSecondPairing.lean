import NonlinearEW.SharpSecondWitness

/-!
# Exact pairing of the nonlinear tail with a deterministic ordered witness
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma First.const_mul {G : Z → Env → ℝ} (h : First N P α G) (C : ℝ) :
    First N P α (fun y n => C * G y n) := by
  refine ⟨measurable_const.mul h.meas,fun z y n hz => by rw [h.pred z y n hz],?_⟩
  simp_rw [eNorm_mul,lintegral_const_mul' _ _ (eNorm_ne_top (x:=C))]
  exact ENNReal.mul_ne_top eNorm_ne_top h.finite

variable {L : Z → Z → ℝ} {A : Set Z}

private lemma slice_pairing (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hL : Box α L A C) (ho : ∀ z y, z.1 ≤ y.1 → L z y = 0)
    (z : Z) (hi : Integrable (fun ω => tailJump D α β a b z (N ω) * insertion α L z (N ω)) P) :
    (∫ ω, tailJump D α β a b z (N ω) * insertion α L z (N ω) ∂P) =
      ∫ y, K D α β a b z y * L z y ∂intensity 2 α := by
  let G := fun y n => q D α a b z *
    fieldLink (weight β a b) 0 (z.1,z.2.1) (pre α β a b) y n
  have hg : First N P α G :=
    (field_first hN hα hβ.le ha hb (z.1,z.2.1)).const_mul _
  have he : (fun ω => tailJump D α β a b z (N ω) * insertion α L z (N ω)) =ᵐ[P]
      fun ω => compInt G (intensity 2 α) (N ω) * insertion α L z (N ω) := by
    filter_upwards [tail_slice D hN hα hβ.le ha hb z] with ω hω
    simp only [hω,G,compInt,integral_const_mul,mul_sub]
  let V := fun y (_ : Ω) => L z y + L y z
  have hv : Measurable (uncurry V) :=
    ((hL.row z).comp measurable_fst).add ((hL.flip.row z).comp measurable_fst)
  have hv' : Integrable (fun v : Z × Ω => G v.1 (N v.2) * V v.1 v.2) ((intensity 2 α).prod P) :=
    hg.joint.mul_bdd hv.aestronglyMeasurable (ae_of_all _ fun v =>
      (abs_add_le _ _).trans (add_le_add (hL.bounded z v.1) (hL.bounded v.1 z)))
  have hIns := inserted_meas (N:=N) (X:=insertion α L z) fun n _ => hL.section_meas n z
  have hs := hg.shift hN (H:=insertion α L z) (hL.section_meas N z) hIns hv
    (ae_of_all _ fun y => (hL.inserted hN z).mono fun _ h => h y) (hi.congr he) hv'
  refine (integral_congr_ae he).trans (hs.trans (integral_congr_ae ?_))
  filter_upwards with y
  by_cases hy : 0 < y.1 ∧ y.1 < z.1
  · have hm := (pre_int_mean hN hα hβ.le ha hb (y.1,y.2.1) hy.1.le).2
    simp only [V,G,ho y z hy.2.le,add_zero,fieldLink,K,integral_mul_const,integral_const_mul,
      hm,mul_one]
  · simp [G,fieldLink,K,link,hy]

/-- Pairing with a bounded ordered witness in a finite box extracts precisely
the second kernel, even though the full tested field need not have a square
moment. No coupling smallness is used. -/
theorem witness_pairing (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hL : Box α L A C) (ho : ∀ z y, z.1 ≤ y.1 → L z y = 0) :
    Integrable (fun ω => (Y D N α β a b ω - J D α a b (N ω)) * double α L (N ω)) P ∧
    (∫ ω, (Y D N α β a b ω - J D α a b (N ω)) * double α L (N ω) ∂P) =
      ∫ z, ∫ y, K D α β a b z y * L z y ∂intensity 2 α ∂intensity 2 α := by
  have hd := inserted_meas (N:=N) (X:=double α L) fun _ _ => double_meas α hL.meas
  obtain ⟨hi,hi',he⟩ := tail_shift D hN hα h₂ hβ ha hb (H:=double α L)
    (double_meas α hL.meas) hd (hL.insertion_meas N)
    (ae_of_all _ (hL.pair_insert hN ho)) (hL.double_four hN ho) (hL.insertion_four hN)
  exact ⟨hi,he.trans (integral_congr_ae (hi'.mono (slice_pairing D hN hα hβ ha hb hL ho)))⟩

/-- In particular the pairing equals the witness energy when the witness
is a deterministic restriction of the ordered kernel. -/
theorem witness_energy (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hL : Box α L A C) (he : ∀ z y, L z y = 0 ∨ L z y = K D α β a b z y) :
    Integrable (fun ω => (Y D N α β a b ω - J D α a b (N ω)) * double α L (N ω)) P ∧
    (∫ ω, (Y D N α β a b ω - J D α a b (N ω)) * double α L (N ω) ∂P) =
      ∫ z, ∫ y, L z y ^ 2 ∂intensity 2 α ∂intensity 2 α := by
  have ho (z y : Z) (h : z.1 ≤ y.1) : L z y = 0 :=
    (he z y).elim id fun hh => hh.trans (K_before D α β a b z y h)
  have hh (z y : Z) : K D α β a b z y * L z y = L z y ^ 2 := by
    rcases he z y with h|h <;> simp [h,sq]
  simpa only [hh] using witness_pairing D hN hα h₂ hβ ha hb hL ho

end NonlinearEW.Sharp
