import NonlinearEW.SharpSecondThin
import NonlinearEW.PastHeat

/-!
# A bounded positive portion of the deterministic terminal response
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
namespace Thin

variable {d r : ℝ}

def spotTest (d r : ℝ) := (spot D d r).indicator (fun u => D.phi u ^ 2)

def spotMass (d r : ℝ) := ∫ u, spotTest D d r u

lemma spotTest_nn (d r : ℝ) (u : SpaceTime 2) : 0 ≤ spotTest D d r u :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma spotTest_int (d r : ℝ) : Integrable (spotTest D d r) :=
  (phi_sq D).indicator (spot_meas D d r)

lemma spotMass_nn (d r : ℝ) : 0 ≤ spotMass D d r := integral_nonneg (spotTest_nn D d r)

lemma response_mass : (∫ u, D.phi u) = D.t * ∫ x, D.h x := by
  have hs (s : ℝ) : (∫ x, D.phi (s,x)) =
      (Ioo 0 D.t).indicator (fun _ => ∫ x, D.h x) s := by
    by_cases h : s ∈ Ioo 0 D.t
    · simpa [Flat.Probe.phi,h] using
        Compensator.evolve_mass D.measurable D.integrable (sub_pos.mpr h.2)
    · simp [Flat.Probe.phi,h]
  rw [Measure.volume_eq_prod,integral_prod _ (phi_int D)]
  simp_rw [hs]
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,Measure.real_def,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal D.ht.le,smul_eq_mul]

lemma spot_exists (hh : 0 < ∫ x, D.h x) : ∃ d r, 0 < d ∧ 0 < spotMass D d r := by
  by_contra! h
  have hs : ∀ᵐ u, ∀ k l : ℕ, spotTest D (invLevel k) l u = 0 := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (spotTest_nn D _ _))
      (spotTest_int D _ _)).mp (le_antisymm (h _ _ (invLevel_pos k)) (spotMass_nn D _ _))
  have hz : D.phi ≤ᵐ[volume] 0 := by
    filter_upwards [hs] with u hu
    change D.phi u ≤ 0
    by_contra! hp
    have ht : u.1 ∈ Ioo 0 D.t := by
      by_contra hc
      simp [Flat.Probe.phi,hc] at hp
    obtain ⟨k,hk⟩ := (tendsto_invLevel.eventually (gt_mem_nhds ht.1)).exists
    obtain ⟨l,hl⟩ := exists_nat_ge ‖u.2‖
    have hm : u ∈ spot D (invLevel k) l := ⟨le_of_lt hk,ht.2,hl,hp⟩
    have he := hu k l
    rw [spotTest,indicator_of_mem hm] at he
    exact (sq_pos_of_pos hp).ne' he
  have he := integral_mono_ae (phi_int D) (integrable_zero _ _ _) hz
  simp only [response_mass D,Pi.zero_apply,integral_zero] at he
  exact (mul_pos D.ht hh).not_ge he


end Thin

end NonlinearEW.Sharp
