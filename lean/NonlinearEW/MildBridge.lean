import NonlinearEW.FlatPower
import NonlinearEW.HeatVariance
import NonlinearEW.FlatPoint
import StablePAM.Solution.PoissonMildIntegral

/- The equation uses the limit in probability of all lower
   mark cutoffs in the convolution, with the predictable, full field inside.
   Uniqueness below is uniqueness of the integral, not of arbitrary solutions. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set NonlinearEW
open NonlinearEW.White
open scoped Topology NNReal ENNReal
noncomputable section
namespace NonlinearEW.Flat

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β : ℝ}

theorem flat_mild (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : α < 2) (hβ : 0 ≤ β) :
    Measurable[(positiveNoiseFiltration N).predictable.prod inferInstance]
      (fun v : (ℝ≥0 × Ω) × Space 2 => predictableSolution α β N v.1 v.2) ∧
    ∀ (t : ℝ≥0) (x : Space 2),
      (Profile.flat.full N α β (t,x) =ᵐ[P] fun ω => predictableSolution α β N (t,ω) x) ∧
      (∃! I : Ω →ₘ[P] ℝ, TendstoInMeasure P
        (fun a => predictableCutoffConvolution N α β a (t,x)) (𝓝[>] 0) I) ∧
      ∀ I : Ω →ₘ[P] ℝ, TendstoInMeasure P
        (fun a => predictableCutoffConvolution N α β a (t,x)) (𝓝[>] 0) I →
        ∀ᵐ ω ∂P, predictableSolution α β N (t,ω) x = 1 + I ω := by
  refine ⟨measurable_predictableSolution α β N, ?_⟩
  intro t x
  refine ⟨(Profile.flat_eq hN ha hβ t.2).trans
    (Filter.EventuallyEq.symm (ae_predictableSolution_eq hN ha hβ t x)), ?_⟩
  exact exists_unique_poisson_mild_integral hN ha hb (by norm_num; linarith) hβ t x

def mildObservation (D : Flat.Probe) (N : Kernel Ω Profile.Z) (α β : ℝ) (ω : Ω) :=
  (∫ x, D.h x * (predictableSolution α β N (⟨D.t,D.ht.le⟩,ω) x - 1)) /
    ((α * β ^ α / (2 - α)) ^ α⁻¹)

attribute [local irreducible] Profile.full
set_option maxHeartbeats 650000 in
/-- A pointwise a.s. identity is passed through the spatial integral by
    measurability and Fubini, not by an uncountable intersection. -/
theorem spatial_mild_eq (D : Flat.Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, ∀ᵐ x, Profile.flat.full N α β (D.t,x) ω =
      predictableSolution α β N (⟨D.t,D.ht.le⟩,ω) x := by
  have htx : Measurable (fun r : Space 2 × Ω => (D.t,r.1)) :=
    measurable_const.prodMk measurable_fst
  have hl : Measurable (fun r : Space 2 × Ω => Profile.flat.full N α β (D.t,r.1) r.2) :=
    (Profile.flat.full_meas (α:=α) (β:=β) (N:=N)).comp
      (htx.prodMk (measurable_snd : Measurable (Prod.snd : Space 2 × Ω → Ω)))
  have hr : Measurable (fun r : Space 2 × Ω => uStar α β (N r.2) (D.t,r.1)) :=
    (measurable_uStar α β (d:=2)).comp
      (htx.prodMk (N.measurable.comp (measurable_snd : Measurable (Prod.snd : Space 2 × Ω → Ω))))
  have h := (Measure.ae_ae_comm (μ:=volume) (ν:=P)
    (p:=fun (x : Space 2) ω => Profile.flat.full N α β (D.t,x) ω = uStar α β (N ω) (D.t,x))
    (measurableSet_eq_fun hl hr)).mp
      (ae_of_all _ fun x => (Profile.flat_eq (q:=(D.t,x)) hN ha hβ D.ht.le).trans
        (Filter.EventuallyEq.symm (ae_uStar_eq (q:=(D.t,x)) hN ha hβ D.ht.le)))
  filter_upwards [h,ae_predictableSolution_eq_uStar (β:=β) hN] with ω he hu
  filter_upwards [he] with x hx
  exact hx.trans (hu ⟨D.t,D.ht.le⟩ x).symm

theorem tested_mild_int (D : Flat.Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : α < 2) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂P, Integrable (fun x =>
      D.h x * (predictableSolution α β N (⟨D.t,D.ht.le⟩,ω) x - 1)) := by
  filter_upwards [(D.data.field_int hN ha hb hβ).prod_left_ae,
    spatial_mild_eq D hN ha hβ] with ω hi he
  apply hi.congr
  filter_upwards [he] with x hx
  change D.h x * (D.data.u N α β (D.t,x) ω - evolve (fun _ => 1) D.t x) = _
  rw [D.field N α β (D.t,x) D.ht,Flat.heat_one D.ht,hx]

theorem tested_mild_eq (D : Flat.Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) :
    D.fluctuation N α β =ᵐ[P] mildObservation D N α β := by
  filter_upwards [spatial_mild_eq D hN ha hβ] with ω he
  unfold Flat.Probe.fluctuation mildObservation
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun v : ℝ => D.h x * (v - 1)) hx

theorem tested_mild_law (D : Flat.Probe) (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) :
    P.map (mildObservation D N α β) = P.map (D.fluctuation N α β) :=
  Measure.map_congr (tested_mild_eq D hN ha hβ).symm
end

theorem joint_mild {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (D : ι → Flat.Probe) (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n => Joint.vector fun i => mildObservation (D i) (N n) (α n) (β n))
      atTop id P (multivariateGaussian 0
        (Matrix.of fun i j => ∫ q, (D i).phi q * (D j).phi q)) := by
  refine (Flat.joint_limit D hN ha hb hβ h ((Flat.weak_iff ha hb hβ h).mpr hg)).congr ?_
    (Filter.EventuallyEq.rfl)
  intro n
  filter_upwards [ae_all_iff.mpr (fun i => tested_mild_eq (D i) (hN n) (ha n) (hβ n).le)]
    with ω he
  ext i
  exact he i

/-- Check the identity of the limiting driving noise by observing the normalized
    input and the predictable mild solution in the *same* row. The joint Gram
    matrix includes the input/output inner products, including repeated kernels.
    This is the weak-coupling assertion only. -/
theorem joint_noise_mild {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (G : ι → Test 2) (D : κ → Flat.Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0))
    {X : ι → (n : ℕ) → Ω n → ℝ}
    (hX : ∀ i n, IsIntegral (G i) (α n) (N n) (P n) (X i n)) :
    TendstoInDistribution
      (fun n => Joint.vector (Sum.elim (fun i => X i n)
        (fun j => mildObservation (D j) (N n) (α n) (β n))))
      atTop id P (multivariateGaussian 0
        (Joint.gram (Sum.elim G (fun j => (D j).data.o.asTest)))) := by
  choose Z hZ using fun j n =>
    exists_integral (D j).data.o.asTest (hN n) (ha n) (hb n)
  let B : ι ⊕ κ → Test 2 := Sum.elim G (fun j => (D j).data.o.asTest)
  let I : ι ⊕ κ → (n : ℕ) → Ω n → ℝ := Sum.elim X Z
  let Y : ι ⊕ κ → (n : ℕ) → Ω n → ℝ :=
    Sum.elim X (fun j n => (D j).data.normalized (N n) (α n) (β n))
  have H : TendstoInDistribution (fun n => Joint.vector (fun i => Y i n)) atTop id P
      (multivariateGaussian 0 (Joint.gram B)) := by
    refine Joint.joint_of_comparison B hN ha hb h (X:=I) (Y:=Y) ?_ ?_ ?_ ?_
    · rintro (i|j) n
      · exact hX i n
      · exact (hZ j n).1
    · rintro (i|j) n
      · exact (hX i n).meas
      · exact (D j).data.normalized_meas
    · rintro (i|j) n
      · exact (hX i n).int
      · exact (D j).data.normalized_int (hN n) (ha n) (hb n) (hβ n).le
    · rintro (i|j)
      · simp [I,Y]
      · exact (D j).data.affine_comparison (D j).affine hN ha hb hβ h
          ((Flat.weak_iff ha hb hβ h).mpr hg) (fun n => (hZ j n).1)
  refine H.congr ?_ Filter.EventuallyEq.rfl
  intro n
  filter_upwards [ae_all_iff.mpr (fun j => tested_mild_eq (D j) (hN n) (ha n) (hβ n).le)]
    with ω he
  ext i
  cases i with
  | inl i => rfl
  | inr j =>
    change (D j).data.normalized (N n) (α n) (β n) ω = _
    rw [Flat.Probe.normalization]
    exact he j

section RateTransfer
open NonlinearEW.Flat
variable {α β : ℕ → ℝ}

theorem mild_weak_rate (D : Probe)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0))
    (hh : 0 < ∫ x, (D.h x)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      wassersteinOne ((P n).map (mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤ ENNReal.ofReal (C * errorScale (α n) (β n)) := by
  obtain ⟨C,hC,lim⟩ := weak_rate D hN ha hb hβ h hg hh
  refine ⟨C,hC,?_⟩
  filter_upwards [lim] with n hn
  rw [tested_mild_law D (hN n) (ha n) (hβ n).le]
  exact hn

theorem mild_small_rate (D : Probe)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)^2) atTop (𝓝 0))
    (hh : 0 < ∫ x, (D.h x)^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (c * (2-α n)) ≤ wassersteinOne ((P n).map (mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ∧
      wassersteinOne ((P n).map (mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤ ENNReal.ofReal (C * (2-α n)) := by
  obtain ⟨c,C,hc,hC,lim⟩ := small_rate D hN ha hb hβ h hg hh
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [lim] with n hn
  rw [tested_mild_law D (hN n) (ha n) (hβ n).le]
  exact hn

end RateTransfer

section PointTransfer
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

theorem mild_point_uniform (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hsmall : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0))
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ x : Space 2,
      (∫ ω, |predictableSolution (α n) (β n) (N n) (t,ω) x - 1| ∂P n) < ε := by
  filter_upwards [flat_point_uniform hN ha hb hβ h hsmall hT hε] with n hn
  intro t ht x
  have he := ((flat_mild (hN n) (ha n) (hb n) (hβ n).le).2 t x).1
  refine lt_of_eq_of_lt ?_ (hn t t.2 ht x)
  apply integral_congr_ae
  filter_upwards [he] with ω hv
  exact congrArg (fun v => |v-1|) hv.symm

end PointTransfer

end NonlinearEW.Flat
