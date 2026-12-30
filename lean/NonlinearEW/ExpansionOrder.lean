import NonlinearEW.ExpansionFixed

/-! A deterministic bound of order t² times the coupling parameter. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)


def leading (M C : ℝ) := C * tripleCost D M
def cubic (M C : ℝ) := C * (16 * testCost D M +
  80^2 * (kernelCost D M ^ 2 + 2 * sideCost D M * kernelCost D M))
def linearCost (M C : ℝ) := C * (2 * testCost D M + kernelCost D M)
def removed (M C : ℝ) := C * (4 * (phiMass D * M ^ 2))
def fourthOrder (M C : ℝ) := C * (80^2 * D.bound ^ 2 * kernelCost D M)

lemma band_eq (M C t δ c η : ℝ) :
    bandError D M C t δ c η =
      leading D M C * (t * η ^ 2) +
      cubic D M C * c ^ 2 + linearCost D M C * (t^2*c) +
      removed D M C * (t * (η ^ 2 / δ)) + fourthOrder D M C * (δ^2*c) := by
  unfold bandError leading cubic linearCost removed fourthOrder fourthCost
  ring

lemma band_order {t δ c η L G : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hd : δ ≤ t) (ht : t ≤ 1) (hg : 0 ≤ G) (hg' : G ≤ t ^ 2)
    (hc : 0 ≤ c) (hc' : c ≤ L*G) (hs : η^2 ≤ G*δ^2) :
    bandError D M C t δ c η ≤ bandError D M C 1 1 L 1 * (t^2*G) := by
  have h := hδ.trans_le hd
  have hd' := sq_le_sq' (by linarith) hd
  have hη := hs.trans (mul_le_mul_of_nonneg_left hd' hg)
  have h₁ : t * η^2 ≤ t^2*G :=
    (mul_le_of_le_one_left (sq_nonneg _) ht).trans (hη.trans_eq (mul_comm _ _))
  have h₂ : c^2 ≤ L^2 * (t^2 * G) := by
    refine (pow_le_pow_left₀ hc hc' 2).trans ?_
    rw [mul_pow]
    gcongr
    rw [sq G]
    exact mul_le_mul_of_nonneg_right hg' hg
  have h₃ : t^2*c ≤ L * (t^2*G) := (mul_le_mul_of_nonneg_left hc' (sq_nonneg _)).trans_eq (by ring)
  have h₄ : t * (η^2 / δ) ≤ t^2 * G := by
    have hu : η^2/δ ≤ G*δ := (div_le_iff₀ hδ).mpr (hs.trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left hu h.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hg) h.le).trans_eq (by ring)
  have h₅ := (mul_le_mul_of_nonneg_right hd' hc).trans h₃
  have ha : 0 ≤ leading D M C :=
    mul_nonneg hC (mul_nonneg (cap_nn D hM) (tangentCost_nn D hM))
  have hB := testCost_nn D hM
  have hK := kernelCost_nn D hM
  have hS := sideCost_nn D M
  have hb : 0 ≤ cubic D M C := by unfold cubic; positivity
  have hl : 0 ≤ linearCost D M C := by unfold linearCost; positivity
  have hr : 0 ≤ removed D M C := by unfold removed; positivity [phiMass_nn D]
  have hf : 0 ≤ fourthOrder D M C := by unfold fourthOrder; positivity
  rw [band_eq,band_eq]
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
    (mul_le_mul_of_nonneg_left h₃ hl)) (mul_le_mul_of_nonneg_left h₄ hr))
    (mul_le_mul_of_nonneg_left h₅ hf)).trans_eq ?_
  ring

end NonlinearEW.Sharp.Expansion
