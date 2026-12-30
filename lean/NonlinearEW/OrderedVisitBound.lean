import NonlinearEW.OrderedIndependent
import NonlinearEW.OrderedHolder

/-!
# Propagation of bridge moment bounds through the insertion formula

Independence is needed within each ordered product. Hölder's inequality
couples two products on overlapping sets of gaps.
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

def BridgeBound (N : Kernel Ω (Atom (Fin 2 → ℝ))) (P : Measure Ω) (w : ℝ → ℝ≥0∞)
    (c T r : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (s : ℝ) (y : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)), s < q.1 → q.1 - s ≤ T →
    (∫⁻ ω, sol heat w s (kprof heat s y) c (N ω) q ^ r ∂P) ≤ B * heat (q.1-s) q.2 y ^ r

namespace BridgeBound

theorem visit_bound (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w) (hr : 0 ≤ r)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1-s ≤ T) (hp : between s n q.1 p) :
    (∫⁻ ω, visits heat w s (kprof heat s y) c (N ω) n q p ^ r ∂P) ≤
      B ^ (n+1) * traces heat (kprof heat s y) n q p ^ r := by
  induction n generalizing p q with
  | zero =>
    rw [zero_add,pow_one]
    exact h s y q hq hT
  | succ n ih =>
    rw [visits_moment_step (g:=kprof heat s y) hN measurable_heat hw (isHarmonic_heat s y).measurable c q hp hr]
    have ha := hp.1.1
    have hb := hp.1.2
    refine (mul_le_mul'
      (ih (q:=((p 0).1,(p 0).2.1)) ha (by dsimp; linarith) hp.2)
      (h (p 0).1 (p 0).2.1 q hb (by linarith))).trans (le_of_eq ?_)
    rw [traces,ENNReal.mul_rpow_of_nonneg _ _ hr,pow_succ B (n+1),mul_mul_mul_comm]

theorem selected (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w) (hr : 0 ≤ r)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1-s ≤ T) (hp : between s n q.1 p)
    {J : Finset ℕ} (hj : J ⊆ Finset.range n) :
    (∫⁻ ω, coefficient heat w s (kprof heat s y) c (N ω) n q p J ^ r ∂P) ≤
      B ^ (J.card+1) *
        heatProduct w s (kprof heat s y) J.card q (subrow n p (bits J)) ^ r := by
  have hm := visits_measurable (N:=N) (g:=kprof heat s y) measurable_heat hw (isHarmonic_heat s y).measurable
    s c J.card q (subrow n p (bits J))
  simp only [coefficient,heatProduct_subrow q hp hj,ENNReal.mul_rpow_of_nonneg _ _ hr]
  rw [lintegral_mul_const _ (hm.pow_const r),← mul_assoc]
  exact mul_le_mul' (h.visit_bound hN hw hr y hq hT (between_selection hp hj)) le_rfl

theorem full (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w) (hr : 0 ≤ r)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1-s ≤ T) (hp : between s n q.1 p) :
    (∫⁻ ω, coefficient heat w s (kprof heat s y) c (N ω) n q p (Finset.range n) ^ r ∂P) ≤
      B ^ (n+1) * heatProduct w s (kprof heat s y) n q p ^ r := by
  have hm := visits_measurable (N:=N) (g:=kprof heat s y) measurable_heat hw (isHarmonic_heat s y).measurable s c n q p
  simp only [coefficient_all,heatProduct_eq q hp,ENNReal.mul_rpow_of_nonneg _ _ hr]
  rw [lintegral_mul_const _ (hm.pow_const r),← mul_assoc]
  exact mul_le_mul' (h.visit_bound hN hw hr y hq hT hp) le_rfl

theorem mixed (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w) (hr : 1 < r) (hb : 1 ≤ B)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1-s ≤ T) (hp : between s n q.1 p)
    {J : Finset ℕ} (hj : J ⊆ Finset.range n) :
    (∫⁻ ω, coefficient heat w s (kprof heat s y) c (N ω) n q p (Finset.range n) *
        coefficient heat w s (kprof heat s y) c (N ω) n q p J ^ (r-1) ∂P) ≤
      B ^ (n+1) * heatProduct w s (kprof heat s y) n q p *
        heatProduct w s (kprof heat s y) J.card q (subrow n p (bits J)) ^ (r-1) := by
  have he : J.card ≤ n := by simpa using Finset.card_le_card hj
  exact mixed_holder hr (coefficient_meas hw (isHarmonic_heat s y).measurable q _)
    (coefficient_meas hw (isHarmonic_heat s y).measurable q J)
    (h.full hN hw (zero_le_one.trans hr.le) y hq hT hp)
    ((h.selected hN hw (zero_le_one.trans hr.le) y hq hT hp hj).trans
      (mul_le_mul' (pow_le_pow_right₀ hb (Nat.succ_le_succ he)) le_rfl))

end BridgeBound
end NonlinearEW.Ordered
