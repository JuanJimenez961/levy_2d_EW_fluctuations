import NonlinearEW.OrderedPowerSeries

/-!
# Uniform second moment of the finite-band comparison variable
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}
open Finset
open NonlinearEW.Positive (delta delta_inversion)
variable {H : Env (Fin 2 → ℝ) → ℝ} {u : ℝ≥0∞}
open NonlinearEW.Positive (badBound badRate bridgeConstant)
attribute [local irreducible] response D profileVersion
variable {ρ D₀ : ℝ}

def bridgeVariance (G ρ T : ℝ) := bridgeConstant G ρ T * G

lemma bridgeVariance_pos (hG : 0 < G) (hT : 0 < T) (ρ : ℝ) :
    0 < bridgeVariance G ρ T :=
  mul_pos (NonlinearEW.Positive.bridgeConstant_pos _ _ hT) hG

lemma bridgeX_meas : Measurable (bridgeX α β b L t x y) := by
  unfold bridgeX
  exact (((measurable_profileVersion α (measurable_weight β b L) 0 (mass α β b L)
    (g:=kprof heat 0 y) (isHarmonic_heat 0 y).measurable).comp
      ((measurable_const (a:=(t,x))).prodMk measurable_id)).div_const _)

namespace PowerBand

lemma X_integrable (h : PowerBand α β b L T κ G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (ht : 0 < t) (x y : Fin 2 → ℝ) :
    Integrable (fun ω => bridgeX α β b L t x y (N ω)) P :=
  ((h.data y).profile_integrable hN (t,x) ht.le).div_const _

theorem Y_square (h : PowerBand α β b L T κ G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (ht : 0 < t) (hT : t ≤ T) (x y : Fin 2 → ℝ) :
    MemLp (fun ω => bridgeY α β b L t x y (N ω)) 2 P ∧
      (∫ ω, bridgeY α β b L t x y (N ω) ^ 2 ∂P) ≤ bridgeVariance G ρ T + 1 := by
  have hr := h.region
  have hd := h.data y
  have ha := (zero_lt_one.trans h.alpha).le
  have h₂ := NonlinearEW.Positive.bridge_second ha h.upper h.coupling h.lower.le
    hr.cap_pos ht hT h.scale hr.lambda.le hr.inside hr.denominator x y
  let Z := fun ω => h₂.value hN ω / (heat t x y).toReal
  have hz : Z =ᵐ[P] fun ω => bridgeY α β b L t x y (N ω) := by
    filter_upwards [h₂.value_ae hN (hd.masked_first (atomChi_mask _ _ _ _ _) (t,x) ht.le)]
      with ω hω
    unfold bridgeY masked
    exact congrArg (fun u => u / (heat t x y).toReal) hω
  have hl : MemLp Z 2 P := by
    simpa only [Z,div_eq_mul_inv] using (h₂.value_memLp hN).mul_const (heat t x y).toReal⁻¹
  have hm : (∫ ω, Z ω ∂P) = 1 := by
    unfold Z
    rw [integral_div,h₂.mean hN]
    simp only [maskedKernel,atomChi_zero,one_mul,heatKernel,heatProduct,kprof,sub_zero]
    exact div_self (heat_real_pos ht _ _).ne'
  have hv : (∫⁻ ω, ‖Z ω - 1‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (bridgeVariance G ρ T) := by
    refine normalized_variance (heat_ne_zero ht x y) (heat_finite _ _ _) ?_
    have he := h₂.variance_enorm hN
    simp only [maskedKernel,atomChi_zero,one_mul,heatKernel,heatProduct,kprof,sub_zero] at he
    exact he.trans_le ((NonlinearEW.Positive.bridge_kernel_sum ha h.upper h.coupling h.lower.le
      hr.cap_pos ht hT h.scale hr.lambda.le hr.inside hr.denominator x y).trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hr.bridge_variance.trans
          (mul_le_mul_of_nonneg_left hr.bound
            (NonlinearEW.Positive.bridgeConstant_pos _ _ hr.horizon).le)))))
  refine ⟨(memLp_congr_ae hz).mp hl,?_⟩
  have he : (∫ ω, bridgeY α β b L t x y (N ω)^2 ∂P) = ∫ ω, Z ω ^ 2 ∂P :=
    integral_congr_ae (hz.symm.mono fun _ hu => congrArg (fun u : ℝ => u^2) hu)
  rw [he,square_eq_variance hl hm,one_pow]
  exact add_le_add_left (variance_real hl hv (bridgeVariance_pos hr.upper_pos hr.horizon _).le) _

end PowerBand
end NonlinearEW.Ordered
