import NonlinearEW.CorrectionEnergyBand
import NonlinearEW.CorrectionEnergy

/-!
# The second moment and the symmetric weighted integral

Isometry at each finite band and convergence in L² identify the second
moment at zero lower cutoff. On the ordered simplex and its transpose
the two terms of the symmetric kernel have disjoint supports.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma square_as_energy {X : Ω → ℝ} (h : AEStronglyMeasurable X P) :
    (∫ ω, X ω ^ 2 ∂P) = (energy P X).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (h.aemeasurable.pow_const 2).aestronglyMeasurable,energy]
  simp only [← Real.eNorm_eq_ofReal (sq_nonneg _),eNorm_pow]

lemma Approximation.square_limit {V : ℕ → Ω → ℝ} {X : Ω → ℝ}
    (H : Approximation P V X) :
    Tendsto (fun n => ∫ ω, V n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, X ω ^ 2 ∂P)) := by
  let W (n : ℕ) := (H.terms n).toLp (V n)
  have hv : Tendsto W atTop (𝓝 (H.mem.toLp X)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm W X H.mem).mpr
    refine H.conv.congr' (Eventually.of_forall fun n => ?_)
    exact eLpNorm_congr_ae ((H.terms n).coeFn_toLp.symm.sub (EventuallyEq.rfl))
  have he {Y : Ω → ℝ} (h : MemLp Y 2 P) :
      (∫ ω, Y ω ^ 2 ∂P) = ‖h.toLp Y‖^2 := by
    rw [square_as_energy h.aestronglyMeasurable,energy_eq h.aestronglyMeasurable,
      Lp.norm_toLp,ENNReal.toReal_pow]
  rw [he H.mem]
  exact (hv.norm.pow 2).congr' (Eventually.of_forall fun n => (he (H.terms n)).symm)

variable [IsProbabilityMeasure P] {N : Kernel Ω Z} [IsSFiniteKernel N]
  (hN : SatisfiesMecke N P (intensity 2 α))

lemma kept_band_energy (α β M : ℝ) (ha : 0 ≤ a) :
    pairEnergy α (kept D α β a (ceiling α M) (gap α)) ≤
      pairEnergy α (kept D α β 0 (ceiling α M) (gap α)) := by
  apply lintegral_mono
  intro v
  rcases kept_nested D ha α β (ceiling α M) (gap α) v.1 v.2 with he|he <;>
    simp [uncurry,he]

include hα h₂ hβ hM hN

theorem second_approximation :
    Approximation P (secondSequence D N α β (ceiling α M) (gap α))
      (second D P N α β (ceiling α M) (gap α)) := by
  have hb : 0 < ceiling α M := mul_pos (zero_lt_one.trans_le hM) (cutoff_pos hα h₂)
  have hl (n : ℕ) := kept_pair D hα h₂ hβ (Cutoff.level_pos hb n)
    (Cutoff.level_le hb.le n) (gap α)
  have he (n : ℕ) := kept_band_energy D α β M (Cutoff.level_pos hb n).le
  have hf := keptMass_energy D hα h₂ hβ hM
  have hi (n : ℕ) := ne_top_of_le_ne_top hf (he n)
  apply Classical.epsilon_spec
  exact l2_limit (fun n => double_meas α (hl n).meas) hf
    (fun n => (double_energy hN (hl n) (hi n)).trans_le (he n))
    (fun n m h => double_orthogonal hN (hl n) (hl m) (hi n) (hi m)
      (kept_nested D (Cutoff.level_anti hb.le h) α β (ceiling α M) (gap α)))

theorem second_moment :
    (∫ ω, second D P N α β (ceiling α M) (gap α) ω ^ 2 ∂P) = keptMass D α β M := by
  have hb : 0 < ceiling α M := mul_pos (zero_lt_one.trans_le hM) (cutoff_pos hα h₂)
  have hv := (second_approximation D hα h₂ hβ hM hN).square_limit
  refine tendsto_nhds_unique hv ((keptMass_band_limit D hα h₂ hβ hM).congr' ?_)
  refine Eventually.of_forall fun n => ?_
  have hl := kept_pair D hα h₂ hβ (Cutoff.level_pos hb n) (Cutoff.level_le hb.le n) (gap α)
  have hi := ne_top_of_le_ne_top (keptMass_energy D hα h₂ hβ hM)
    (kept_band_energy D α β M (Cutoff.level_pos hb n).le)
  have he := double_energy hN hl hi
  exact (square_as_energy hl.meas.aestronglyMeasurable).trans
    ((congrArg ENNReal.toReal he.symm).trans
      (square_as_energy (double_meas α hl.meas).aestronglyMeasurable).symm)

end

end NonlinearEW.Sharp.Expansion
