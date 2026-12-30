import NonlinearEW.PositiveProbeKernel

/-!
# Transport and linear combinations for the unconstrained chaos
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]


theorem series_earlier (hN : SatisfiesMecke N P (intensity 2 α))
    {F G : ℕ → Ordered.Path Plane → ℝ}
    (f : Ordered.SecondSeries (intensity 2 α) T F)
    (g : Ordered.SecondSeries (intensity 2 α) t G)
    (ht : t ≤ T) (he : ∀ n, F (n+1) = G (n+1))
    (hi : ∀ n, Ordered.Inside (n+1) (Ordered.past t) (F (n+1))) :
    Ordered.series hN f.orders = Ordered.series hN g.orders := by
  unfold Ordered.series
  refine tsum_congr fun n => ?_
  have hF : Ordered.Square (Ordered.simplex (intensity 2 α) (n+1) T) (F (n+1)) :=
    ⟨f.meas _,f.kernel_memLp n⟩
  have hp : (hF.earlier (hi n) ht).lp.toLp _ = g.orders n := by
    apply Lp.ext
    exact (hF.earlier (hi n) ht).lp.coeFn_toLp.trans
      ((EventuallyEq.of_eq (he n)).trans (g.orders_ae n).symm)
  have hh := Lp.ext (hF.variable_earlier hN (hi n) ht)
  rw [Ordered.Square.variableL2,Ordered.Square.variableL2,hp] at hh
  exact hh

theorem probe_series (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (D : Flat.Probe) (hw : Ordered.AdmissibleData α β L D.t T κ G) :
    unrestricted hN h (probe_endpoint D hw.horizon).control w =
      Ordered.series hN (hw.freeSeries (probe_ends D)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).orders := by
  apply series_earlier _ _ _ hw.horizon
  · exact fun n => probe_kernel_same D hw.horizon _ _ _ n
  · intro n
    rw [freeFamily,freeKernel_same _ _ _ _ hw.horizon (probe_endpoint D le_rfl).support]
    exact freeKernel_inside _ _ _ _ _

theorem probe_spatial (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (D : Flat.Probe) (hw : Ordered.AdmissibleData α β L D.t T κ G) (ω : Ω) :
    hw.spatial hN (probe_ends D) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ω =
      (∫ x, D.h x) + unrestricted hN h (probe_endpoint D hw.horizon).control w ω := by
  rw [probe_series hN h w D hw,Ordered.AdmissibleData.spatial,Ordered.SecondSeries.value]
  simp only [Ordered.maskedSpatialKernel,atomChi_zero,one_mul,Ordered.spatialKernel,
    Ordered.heatKernel,Ordered.heatProduct,Profile.flat,ENNReal.toReal_one,mul_one]

theorem freeKernel_assembly (B : ι → ℝ × Plane → ℝ) (c : ι → ℝ)
    (τ β L t : ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    freeKernel τ β L t (assembly B c) n p = ∑ i, c i * freeKernel τ β L t (B i) n p := by
  by_cases hd : descending (n+1) t (clockRow p)
  · simp only [freeKernel,weighted,indicator,Set.mem_ofPred_eq,hd,ite_true,assembly]
    rw [Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · simp [freeKernel,weighted,hd]

section
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem linear_ae (c : ι → ℝ) (X : ι → Lp ℝ 2 ν) :
    ⇑(∑ i, c i • X i) =ᵐ[ν] fun y => ∑ i, c i * X i y := by
  filter_upwards [Lp.coeFn_finsetSum univ (fun i => c i • X i),
    ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (X i)] with y hy hy'
  rw [hy,Finset.sum_apply]
  exact sum_congr rfl fun i _ => hy' i

end

section
variable {B : ι → ℝ × Plane → ℝ} {H V : ι → ℝ}

theorem freeOrders_assembly (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (g : ∀ i, Endpoint T (B i) (H i) (V i)) (c : ι → ℝ) (n : ℕ) :
    (h.free_family (Endpoint.combine g c).control w).orders n =
      ∑ i, c i • (h.free_family (g i).control w).orders n := by
  apply Lp.ext
  refine ((h.free_family (Endpoint.combine g c).control w).orders_ae n).trans ?_
  refine EventuallyEq.trans ?_ (linear_ae c (fun i => (h.free_family (g i).control w).orders n)).symm
  filter_upwards [ae_all_iff.mpr fun i => (h.free_family (g i).control w).orders_ae n] with p hp
  rw [freeFamily,freeKernel_assembly]
  exact sum_congr rfl fun i _ => congrArg (c i * ·) (hp i).symm

theorem unrestricted_assembly (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (g : ∀ i, Endpoint T (B i) (H i) (V i)) (c : ι → ℝ) :
    unrestricted hN h (Endpoint.combine g c).control w =
      ∑ i, c i • unrestricted hN h (g i).control w := by
  have hi (i : ι) := (Ordered.hasSum_series hN
    (h.free_family (g i).control w).summable).const_smul (c i)
  refine (Ordered.hasSum_series hN
    (h.free_family (Endpoint.combine g c).control w).summable).unique ?_
  refine (hasSum_sum (s := univ) (fun i _ => hi i)).congr_fun ?_
  intro n
  rw [freeOrders_assembly h w g c n,map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

theorem scaled_assembly (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (g : ∀ i, Endpoint T (B i) (H i) (V i)) (c : ι → ℝ) :
    scaled hN h (Endpoint.combine g c).control w =ᵐ[P]
      fun ω => ∑ i, c i * scaled hN h (g i).control w ω := by
  unfold scaled
  rw [unrestricted_assembly hN h w g c]
  filter_upwards [linear_ae c (fun i => unrestricted hN h (g i).control w)] with ω he
  rw [he,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

end
end NonlinearEW.Positive
