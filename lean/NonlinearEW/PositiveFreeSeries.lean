import NonlinearEW.PositiveFreeKernel

/-!
# Square-integrable noise sums on the grid

Both random variables are identified as sums of elements in the same
orthogonal family. This yields a variance estimate of their difference.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal

variable {m J : ℕ} {G ρ : ℝ}

def freeFamily (τ β L t : ℝ) (B : ℝ × Plane → ℝ) : ℕ → Ordered.Path Plane → ℝ
  | 0 => 0
  | n+1 => freeKernel τ β L t B n

theorem Setup.free_family (h : Setup α β κ L b) (g : Control t B H U)
    (w : Region κ (β*L) (2-α) t G ρ) :
    Ordered.SecondSeries (intensity 2 α) t (freeFamily (2-α) β L t B) := by
  refine ⟨?_,?_⟩
  · rintro (_|n)
    · exact measurable_const
    exact freeKernel_meas _ _ _ _ g.meas _
  · have hz := tsum_le_tsum (fun n => h.freeKernel_bound g n)
    rw [ENNReal.tsum_mul_right] at hz
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (hz.trans (mul_le_mul_left (free_series_bound h.upper h.strength h.cap_pos le_rfl
        w.horizon.le w.inside w.denominator) _))

def unrestricted (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (w : Region κ (β*L) (2-α) t G ρ) : Lp ℝ 2 P :=
  Ordered.series hN (h.free_family g w).orders

def gridAtom (h : Setup α β κ L b) (g : Control t B H U) (ht : 0 ≤ t)
    {J : ℕ} [NeZero J] (n : ℕ) (j : Fin J) :
    Lp ℝ 2 (Ordered.simplex (intensity 2 α) (n+1) t) :=
  (h.square g (segment ht j) le_rfl n).lp.toLp _

def gridOrders (h : Setup α β κ L b) (g : Control t B H U) (ht : 0 ≤ t)
    (m J : ℕ) [NeZero J] : Ordered.Orders (intensity 2 α) t :=
  fun n => if n < m then ∑ j : Fin J, gridAtom h g ht n j else 0

theorem gridOrders_ae (h : Setup α β κ L b) (g : Control t B H U) (ht : 0 ≤ t)
    (m J : ℕ) [NeZero J] (n : ℕ) :
    gridOrders h g ht m J n =ᵐ[Ordered.simplex (intensity 2 α) (n+1) t]
      gridKernel m J (2-α) β L t b B n := by
  by_cases hn : n < m
  · rw [gridOrders,ite_eq_left hn]
    filter_upwards [Lp.coeFn_finsetSum univ (gridAtom h g ht n (J:=J)),
      ae_all_iff.mpr (fun j : Fin J => (h.square g (segment ht j) le_rfl n).lp.coeFn_toLp)]
      with p hp hp'
    rw [hp,Finset.sum_apply,gridKernel_sum ht hn]
    exact sum_congr rfl fun j _ => hp' j
  · rw [gridOrders,ite_eq_right hn,gridKernel_zero (not_lt.mp hn)]
    exact Lp.coeFn_zero ..

theorem grid_term_zero (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] (n : ℕ) (hn : n ∉ range m) :
    Ordered.integralL2 hN (n+1) t (gridOrders h g ht m J n) = 0 := by
  rw [gridOrders,ite_eq_right (mt Finset.mem_range.mpr hn),map_zero]

theorem grid_term_eq (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    Ordered.series hN (gridOrders h g ht m J) =
      ∑ j : Fin J, ∑ n ∈ range m, (h.square g (segment ht j) le_rfl n).variableL2 hN := by
  rw [Ordered.series,tsum_eq_sum (grid_term_zero hN h g ht m J),Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [gridOrders,ite_eq_left (mem_range.mp hn),map_sum]
  rfl

theorem grid_series_ae (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    (fun ω => (√(κ*(2-α)))⁻¹ * Ordered.series hN (gridOrders h g ht m J) ω) =ᵐ[P]
      restricted hN h g ht m J := by
  let X (j : Fin J) (n : ℕ) := (h.square g (segment ht j) le_rfl n).variableL2 hN
  rw [grid_term_eq]
  filter_upwards [Lp.coeFn_finsetSum univ (fun j => ∑ n ∈ range m, X j n),
    ae_all_iff.mpr (fun j => Lp.coeFn_finsetSum (range m) (X j))] with ω hω hω'
  change _ * (∑ j, ∑ n ∈ range m, X j n) ω = _
  rw [hω,Finset.sum_apply,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [hω',Finset.sum_apply]; rfl

theorem difference_energy {μ : Measure (Atom Plane)} [SigmaFinite μ]
    (hN : SatisfiesMecke N P μ) {f g : Ordered.Orders μ t}
    (hf : Summable (Ordered.energy f)) (hg : Summable (Ordered.energy g))
    {F G : ℕ → Ordered.Path Plane → ℝ}
    (hF : ∀ n, f n =ᵐ[Ordered.simplex μ (n+1) t] F n)
    (hG : ∀ n, g n =ᵐ[Ordered.simplex μ (n+1) t] G n) :
    Normal.v P (fun ω => Ordered.series hN f ω - Ordered.series hN g ω) =
      (∑' n, ∫⁻ p, ‖F n p - G n p‖ₑ ^ 2 ∂Ordered.simplex μ (n+1) t).toReal := by
  have hs := ((Ordered.summable_iff hN f).mpr hf).sub ((Ordered.summable_iff hN g).mpr hg)
  let k : Ordered.Orders μ t := fun n => f n - g n
  have he : Summable (Ordered.energy k) := by
    rw [← Ordered.summable_iff hN]
    simpa only [k,map_sub] using hs
  have hx : Ordered.series hN k = Ordered.series hN f - Ordered.series hN g := by
    simp only [Ordered.series,k,map_sub]
    exact ((Ordered.summable_iff hN f).mpr hf).tsum_sub ((Ordered.summable_iff hN g).mpr hg)
  have hm (n : ℕ) :
      ENNReal.ofReal (Ordered.energy k n) =
        ∫⁻ p, ‖F n p - G n p‖ₑ ^ 2 ∂Ordered.simplex μ (n+1) t := by
    rw [Ordered.energy,ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (f n) (g n),hF n,hG n] with p hp hf' hg'
    simp only [k,hp,Pi.sub_apply,hf',hg',← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]
  simp_rw [← hm]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  have hn (n : ℕ) : 0 ≤ Ordered.energy k n := integral_nonneg fun _ => sq_nonneg _
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  rw [← Ordered.series_energy hN he,hx]
  exact integral_congr_ae ((Lp.coeFn_sub (Ordered.series hN f) (Ordered.series hN g)).symm.mono
    fun _ hx => congrArg (fun y : ℝ => y^2) hx)

theorem restricted_error (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (w : Region κ (β*L) (2-α) t G ρ)
    (he : maskLoss m (2-α) b ≤ 1/2) (J : ℕ) [NeZero J] :
    Normal.v P (fun ω => (√(κ*(2-α)))⁻¹ * unrestricted hN h g w ω -
      restricted hN h g w.horizon.le m J ω) ≤ loss m J κ (β*L) (2-α) t b * U := by
  have hg := (Ordered.summable_iff hN (gridOrders h g w.horizon.le m J)).mp
    (summable_of_ne_finset_zero (grid_term_zero hN h g w.horizon.le m J))
  have hf := h.free_family g w
  have hw := h.loss_bound w he J
  have hx := h.discarded_sum g w he J
  have he' := difference_energy hN hf.summable hg (F := freeKernel (2-α) β L t B)
    hf.orders_ae (gridOrders_ae h g _ _ _)
  have hk := w.lambda
  have ht := h.tau
  have hu := g.energy
  have hl := hw.1
  have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal (by positivity),← he'] at hz
  have hr := grid_series_ae hN h g w.horizon.le m J
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_left hz (sq_nonneg ((√(κ*(2-α)))⁻¹))) ?_)
  · rw [← v_scale]
    apply integral_congr_ae
    filter_upwards [hr] with ω hω
    rw [← hω,← mul_sub]
    rfl
  · rw [inv_pow,Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp

end NonlinearEW.Positive
