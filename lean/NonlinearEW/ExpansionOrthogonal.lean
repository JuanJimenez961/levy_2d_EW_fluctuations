import NonlinearEW.ExpansionSquare

/-! Orthogonality when a deterministic part of the kernel is removed. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)

lemma energy_add {P : Measure Ω} {f g : Ω → ℝ} (hg : Measurable g)
    (h : ∀ x, g x = 0 ∨ g x = f x) :
    energy P (f-g) + energy P g = energy P f := by
  unfold energy
  rw [← lintegral_add_right _ (hg.eNorm.pow_const _)]
  apply lintegral_congr
  intro x
  rcases h x with he|he <;> simp [he]

lemma energy_ae {P : Measure Ω} {f g : Ω → ℝ} (h : f =ᵐ[P] g) : energy P f = energy P g := by
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  simp only [hω]

include hN in
lemma single_energy {f : Z → ℝ} (hf : Ordered.Domain (intensity 2 α) f) :
    energy P (fun ω => single α f (N ω)) = energy (intensity 2 α) f := by
  have h := (Ordered.PredictableDomain.one_step hN (Positive.Moment.det_domain hf)).2.1
  rw [lintegral_const,measure_univ,mul_one] at h
  exact h

include hN in
lemma single_orthogonal {f g : Z → ℝ} (hf : Ordered.Domain (intensity 2 α) f)
    (hg : Ordered.Domain (intensity 2 α) g) (h : ∀ z, g z = 0 ∨ g z = f z) :
    energy P ((fun ω => single α f (N ω)) - (fun ω => single α g (N ω))) +
      energy P (fun ω => single α g (N ω)) = energy P (fun ω => single α f (N ω)) := by
  have hd : (fun ω => single α (f-g) (N ω)) =ᵐ[P]
      ((fun ω => single α f (N ω)) - (fun ω => single α g (N ω))) :=
    (First.const hf.meas hf.int).sub_ae (First.const hg.meas hg.int) hN
  rw [← energy_ae hd,single_energy hN (f:=f-g) (hf.sub hg),single_energy hN hg,single_energy hN hf]
  exact energy_add hg.meas h

def pairEnergy (α : ℝ) (L : Z → Z → ℝ) :=
  energy ((intensity 2 α).prod (intensity 2 α)) (uncurry L)

lemma pairEnergy_eq {L : Z → Z → ℝ} (h : Pair α L) :
    pairEnergy α L = ∫⁻ z, ∫⁻ y, ‖L z y‖ₑ^2 ∂intensity 2 α ∂intensity 2 α :=
  lintegral_prod _ (h.meas.eNorm.pow_const 2).aemeasurable

include hN in
lemma double_energy {L : Z → Z → ℝ} (h : Pair α L) (hf : pairEnergy α L ≠ ∞) :
    energy P (fun ω => double α L (N ω)) = pairEnergy α L := by
  rw [pairEnergy_eq h] at hf ⊢
  exact double_square hN h hf

include hN in
lemma double_orthogonal {f g : Z → Z → ℝ} (hf : Pair α f) (hg : Pair α g)
    (hff : pairEnergy α f ≠ ∞) (hgf : pairEnergy α g ≠ ∞)
    (h : ∀ z y, g z y = 0 ∨ g z y = f z y) :
    energy P ((fun ω => double α f (N ω)) - (fun ω => double α g (N ω))) +
      energy P (fun ω => double α g (N ω)) = energy P (fun ω => double α f (N ω)) := by
  have he : pairEnergy α (fun z y => f z y - g z y) + pairEnergy α g = pairEnergy α f :=
    energy_add (f:=uncurry f) hg.meas fun u => h u.1 u.2
  have hi := (ENNReal.add_ne_top.mp (he.trans_ne hff)).1
  have hd : (fun ω => double α (fun z y => f z y - g z y) (N ω)) =ᵐ[P]
      ((fun ω => double α f (N ω)) - (fun ω => double α g (N ω))) := double_sub hN hf hg
  rw [← energy_ae hd,double_energy hN (pair_sub hf hg) hi,
    double_energy hN hg hgf,double_energy hN hf hff]
  exact he

end NonlinearEW.Sharp.Expansion
