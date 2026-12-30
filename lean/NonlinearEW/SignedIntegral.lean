import NonlinearEW.Kernels
import StablePAM.Solution.KernelIndependence

/-!
# Signed compensated stable integrals

We use the Mecke model in StablePAM. Opposite signs are handled by restrictions of
the same Poisson measure. No joint characteristic function is assumed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {α : ℝ}

def cut (B : Test d) (α : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ))) (l : ℝ) (ω : Ω) : ℝ :=
  detMarkIntegral α (B.amplitude α) (Ioi l) (N ω)

theorem measurable_cut (B : Test d) (α l : ℝ) : Measurable (cut B α N l) :=
  measurable_detMarkIntegral (B.amplitude_meas α) measurableSet_Ioi

def signSet (B : Test d) : Set (Atom (Fin d → ℝ)) :=
  {w | 0 < B.val (w.1, w.2.1)}

theorem measurable_signSet (B : Test d) : MeasurableSet (signSet B) :=
  measurableSet_lt measurable_const (B.meas.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd)))

omit [IsSFiniteKernel N] in
theorem cut_restrict (B : Test d) (α l : ℝ) (ω : Ω) :
    detMarkIntegral α (B.amplitude α) (Ioi l) ((N ω).restrict (signSet B)) =
      cut B α N l ω := by
  unfold cut detMarkIntegral compInt
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have h : B.val (p.1, p.2.1) ≤ 0 := le_of_not_gt hp
  simp [markAmplitude, Test.amplitude, Test.part, max_eq_right h]

theorem measurable_deterministic_cut (B : Test d) (ha : 1 < α) (hb : α < 2)
    {l : ℝ} (hl : 0 < l) :
    Measurable (detMarkIntegral α (B.amplitude α) (Ioi l)) := by
  exact (measurable_integral_nonnegative
    (measurable_markAmplitude (B.amplitude_meas α) measurableSet_Ioi)
    (markAmplitude_nonneg (B.amplitude_nn ha hb) (Ioi_subset_Ioi hl.le))).sub_const _

theorem independent_parts (hN : SatisfiesMecke N P (intensity d α))
    (B : Test d) (ha : 1 < α) (hb : α < 2) {l : ℝ} (hl : 0 < l) :
    IndepFun (cut B α N l) (cut B.opposite α N l) P := by
  have hd : Disjoint (signSet B) (signSet B.opposite) := by
    rw [Set.disjoint_left]
    intro w hw hn
    change 0 < B.val (w.1, w.2.1) at hw
    change 0 < - B.val (w.1, w.2.1) at hn
    linarith
  have hi := (indepFun_restrict_config hN (measurable_signSet B)
    (measurable_signSet B.opposite) hd).comp
      (measurable_deterministic_cut B ha hb hl) (measurable_deterministic_cut B.opposite ha hb hl)
  exact hi.congr (ae_of_all _ (cut_restrict B α l)) (ae_of_all _ (cut_restrict B.opposite α l))

omit [IsProbabilityMeasure P] in
theorem charFun_difference {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) (u : ℝ) :
    charFun (P.map (X - Y)) u = charFun (P.map X) u * charFun (P.map Y) (-u) := by
  have h (Z : Ω → ℝ) (hz : Measurable Z) (v : ℝ) :
      charFun (P.map Z) v = ∫ ω, charWave v (Z ω) ∂P := by
    rw [charFun_apply_real, integral_map hz.aemeasurable (by fun_prop)]
    simp only [charWave, Complex.ofReal_mul]
  rw [h _ (hx.sub hy), h _ hx, h _ hy]
  have m := (continuous_charWave u).measurable
  have n := (continuous_charWave (-u)).measurable
  refine Eq.trans ?_ ((hi.comp m n).integral_mul_eq_mul_integral
    (m.comp hx).aestronglyMeasurable (n.comp hy).aestronglyMeasurable)
  apply integral_congr_ae
  refine ae_of_all _ (fun ω => ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, charWave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Signed cutoffs use a common threshold and a common Poisson measure. -/
def signedCut (B : Test d) (α : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ))) (l : ℝ) : Ω → ℝ :=
  cut B α N l - cut B.opposite α N l

theorem measurable_signedCut (B : Test d) (α l : ℝ) :
    Measurable (signedCut B α N l) :=
  (measurable_cut B α l).sub (measurable_cut B.opposite α l)

theorem cut_limit (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hb : α < 2) :
    ∃ X : Ω → ℝ, Measurable X ∧ Integrable X P ∧
      Tendsto (fun l => eLpNorm (cut B α N l - X) 1 P) (𝓝[>] 0) (𝓝 0) ∧
      TendstoInMeasure P (cut B α N) (𝓝[>] 0) X := by
  let p := (α+2)/2
  have h₁ : α < p := by unfold p; linarith
  have h₂ : p < 2 := by unfold p; linarith
  exact exists_detMarkIntegral_L1 hN ha h₁ h₂ (B.amplitude_meas α)
    (B.amplitude_nn ha hb) (B.amplitude_int α) (B.amplitude_pow ha hb (ha.trans h₁).le h₂.le)

theorem charFun_cut_limit (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hb : α < 2) {X : Ω → ℝ} (hX : Measurable X)
    (hlim : TendstoInMeasure P (cut B α N) (𝓝[>] 0) X) (u : ℝ) :
    charFun (P.map X) u = Complex.exp ((B.mass α : ℂ) * symbol α u) := by
  rw [charFun_detMarkIntegral hN ha hb (B.amplitude_meas α) (B.amplitude_nn ha hb)
    (B.amplitude_int α) (B.amplitude_pow ha hb ha.le hb.le) hX hlim, B.scaled_mass ha hb, symbol]
  congr 1
  push_cast
  ring

/-- Exact characteristic function, with separate positive and negative masses. -/
def signedCF (B : Test d) (α u : ℝ) : ℂ :=
  Complex.exp ((B.mass α : ℂ) * symbol α u +
    (B.opposite.mass α : ℂ) * symbol α (-u))

structure IsIntegral (B : Test d) (α : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ)))
    (P : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  int : Integrable X P
  approx : Tendsto (fun l => eLpNorm (signedCut B α N l - X) 1 P) (𝓝[>] 0) (𝓝 0)

theorem exists_integral (B : Test d) (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hb : α < 2) :
    ∃ Z : Ω → ℝ, IsIntegral B α N P Z ∧ ∀ u, charFun (P.map Z) u = signedCF B α u := by
  obtain ⟨X,hX,iX,lX,mX⟩ := cut_limit B hN ha hb
  obtain ⟨Y,hY,iY,lY,mY⟩ := cut_limit B.opposite hN ha hb
  have hL : Tendsto (fun l => eLpNorm (signedCut B α N l - (X-Y)) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
    have ht := lX.add lY
    rw [zero_add] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro l
    change eLpNorm ((cut B α N l - cut B.opposite α N l) - (X-Y)) 1 P ≤ _
    rw [sub_sub_sub_comm]
    exact eLpNorm_sub_le le_rfl
  refine ⟨X-Y, ⟨hX.sub hY, iX.sub iY, hL⟩, ?_⟩
  intro u
  obtain ⟨a,ha'⟩ := Filter.exists_seq_tendsto (𝓝[>] (0:ℝ))
  have hleft := (((tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
      one_ne_zero ENNReal.one_ne_top hL).comp ha').tendstoInDistribution
      (fun i => (measurable_signedCut B α (a i)).aemeasurable)).tendsto_charFun u
  have hr := (((mX.comp ha').tendstoInDistribution
      (fun i => (measurable_cut B α (a i)).aemeasurable)).tendsto_charFun u).mul
      (((mY.comp ha').tendstoInDistribution
      (fun i => (measurable_cut B.opposite α (a i)).aemeasurable)).tendsto_charFun (-u))
  rw [charFun_cut_limit B hN ha hb hX mX,
      charFun_cut_limit B.opposite hN ha hb hY mY, ← Complex.exp_add] at hr
  apply tendsto_nhds_unique hleft
  apply hr.congr'
  filter_upwards [ha' self_mem_nhdsWithin] with n hn
  exact (charFun_difference (measurable_cut B α (a n)) (measurable_cut B.opposite α (a n))
    (independent_parts hN B ha hb hn) u).symm

end NonlinearEW
