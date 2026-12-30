import StablePAM.Solution.PoissonMildIntegral
import StablePAM.Noise.DeterministicMarks

/-!
# Almost sure integrability of the full PAM heat link

Above α, a spatially increasing upper mark cutoff supplies a local moment.
Its exceptional event has probability tending to zero. Interpolation with
the first moment gives the required α power on the full space.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α β p γ : ℝ}

def linkValue (α β : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ))) (q z : SpaceTime d) (ω : Ω) :=
  heat (q.1 - z.1) q.2 z.2 * ENNReal.ofReal (uStar α β (N ω) z)

def region (q : SpaceTime d) := (Ioo (0:ℝ) q.1) ×ˢ (univ : Set (Fin d → ℝ))

omit [IsSFiniteKernel N] in
theorem link_meas (α β : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ))) (q : SpaceTime d) :
    Measurable (uncurry (linkValue α β N q)) := by
  exact (measurable_heat_comp (by fun_prop) measurable_const measurable_fst.snd).mul
    (ENNReal.measurable_ofReal.comp
      ((measurable_uStar α β).comp (measurable_fst.prodMk (N.measurable.comp measurable_snd))))

theorem link_first (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hb : α < 2) (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (q : SpaceTime d) :
    ∀ᵐ ω ∂P, (∫⁻ z in region q, linkValue α β N q z ω) ≠ ∞ := by
  have hm := link_meas α β N q
  have hf : (∫⁻ ω, (∫⁻ z in region q, linkValue α β N q z ω) ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (show ENNReal.ofReal q.1 ≠ ∞ from ENNReal.ofReal_ne_top) ?_
    let V := fun t : SpaceTime d × Ω => ENNReal.ofReal (uStar α β (N t.2) t.1)
    have hV : Measurable V := ENNReal.measurable_ofReal.comp
      ((measurable_uStar α β).comp (measurable_fst.prodMk (N.measurable.comp measurable_snd)))
    have hh := lintegral_heat_le hV (fun s y hs => (lintegral_uStar_eq hN ha hb hd hβ s y hs).le) q
    rw [lintegral_lintegral_swap (show AEMeasurable (uncurry fun ω z => linkValue α β N q z ω)
        (P.prod (volume.restrict (region q))) from (hm.comp measurable_swap).aemeasurable)]
    rw [Measure.volume_eq_prod,region,← setLIntegral_eq_prod
      (show Measurable (fun z => ∫⁻ ω, linkValue α β N q z ω ∂P) from hm.lintegral_prod_right')]
    exact hh
  exact (ae_lt_top hm.lintegral_prod_left' hf).mono fun _ h => h.ne

theorem limit_power (hN : SatisfiesMecke N P (intensity d α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hp : 0 < p)
    {E : Ω → ℝ≥0∞} (he : Measurable E) (he' : ∀ ω, E ω ≠ ∞)
    {z : SpaceTime d} (hz : 0 ≤ z.1) {C : ℝ≥0∞}
    (hb : ∀ a, 0 < a → (∫⁻ ω, E ω * cutoffSolTop α β a (N ω) z ^ p ∂P) ≤ C) :
    (∫⁻ ω, E ω * ENNReal.ofReal (uStar α β (N ω) z) ^ p ∂P) ≤ C := by
  let Y := fun k ω => E ω * ENNReal.ofReal (seqSolReal N α β invLevel z k ω) ^ p
  have hm (k) : Measurable (Y k) :=
    he.mul ((measurable_seqSol N α β invLevel z k).ennreal_toReal.ennreal_ofReal.pow_const p)
  have ht : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop
      (𝓝 (E ω * ENNReal.ofReal (uStar α β (N ω) z) ^ p)) := by
    filter_upwards [ae_tendsto_seqLimit (b:=invLevel) hN ha hβ invLevel_pos invLevel_anti hz,
      ae_uStar_eq hN ha hβ hz] with ω hw hs
    rw [hs]
    exact ENNReal.Tendsto.const_mul
      (((ENNReal.continuous_ofReal.tendsto _).comp hw).ennrpow_const p) (Or.inr (he' ω))
  refine le_trans (le_of_eq (lintegral_congr_ae (ht.mono fun _ h => h.liminf_eq.symm)))
    ((lintegral_liminf_le hm).trans ?_)
  apply liminf_le_of_frequently_le'
  exact Frequently.of_forall fun k => (lintegral_mono fun _ => mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le)).trans (hb _ (invLevel_pos k))

end NonlinearEW.Transport
