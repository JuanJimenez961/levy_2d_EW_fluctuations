import NonlinearEW.CoupledProjection
import NonlinearEW.CoupledSpaceVectors

/-! Joint convergence against any finite family of space-time tests and heat probes. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledLaw
open NonlinearEW.Positive NonlinearEW.Positive.Normal

variable {ι : Type*} [Fintype ι] {d : ι → Flat.Probe} {c : ι → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N] {X Y R S : Ω → ℝ}
  {t G H U V T H' U' V' α β κ E D L K κ₀ A q ρ : ℝ} {x : Mesh q A D E}
  {B F : ℝ × Plane → ℝ}

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom Plane)} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {g : ℝ}
  {Y : (n : ℕ) → Ω n → ℝ}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2)) (hg : g ∈ Ioo 0 critical)
  (hl : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 g))

include hN ha hb hβ h hg hl in
theorem vector {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (G : I → Test 2) (hG : ∀ i, Transport.future (G i)) (D : K → Flat.Probe)
    (X : I → (n : ℕ) → Ω n → ℝ)
    (hX : ∀ i n, IsIntegral (G i) (α n) (N n) (P n) (X i n)) :
    TendstoInDistribution (fun n => Joint.vector
      (Sum.elim (fun i => X i n) (fun j => (D j).fluctuation (N n) (α n) (β n)))) atTop
      (Joint.vector (Sum.elim (fun i => Coupled.W (G i)) (fun j => Coupled.output g (D j))))
      P Coupled.probability := by
  have hm (n : ℕ) (i : I ⊕ K) : Measurable (Sum.elim (fun i => X i n)
      (fun j => (D j).fluctuation (N n) (α n) (β n)) i) := by
    cases i with
    | inl i => exact (hX i n).meas
    | inr j => exact fluctuation_meas (D j) (N n) (α n) (β n)
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (Joint.vector_meas (hm n)).aemeasurable)
    (Joint.vector_meas (Coupled.joint_meas g G D)).aemeasurable ?_
  intro r
  rw [Coupled.vector_char ⟨hg.1.le,hg.2⟩ G hG D r]
  have hY n := Joint.integral_linear G (fun i => r (.inl i)) (hN n) (ha n)
    (X := fun i => X i n) (fun i => hX i n)
  have hs := (project hN ha hb hβ h hg hl D (fun j => r (.inr j))
    (Transport.future_combo hG (fun i => r (.inl i))) hY).tendsto_charFun 1
  rw [Measure.map_id] at hs
  refine hs.congr fun n => ?_
  rw [Joint.vector_char (hm n)]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,observed,add_comm]


include hN ha hb hβ h hl in
theorem vector_all (hg₀ : g ∈ Ico 0 critical) {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (G : I → Test 2) (hG : ∀ i, Transport.future (G i)) (D : K → Flat.Probe)
    (X : I → (n : ℕ) → Ω n → ℝ)
    (hX : ∀ i n, IsIntegral (G i) (α n) (N n) (P n) (X i n)) :
    TendstoInDistribution (fun n => Joint.vector
      (Sum.elim (fun i => X i n) (fun j => (D j).fluctuation (N n) (α n) (β n)))) atTop
      (Joint.vector (Sum.elim (fun i => Coupled.W (G i)) (fun j => Coupled.output g (D j))))
      P Coupled.probability := by
  rcases hg₀.1.eq_or_lt with h₀|h₀
  · subst g
    let B : I ⊕ K → Test 2 := Sum.elim G (fun j => (D j).data.o.asTest)
    have hs : ∀ i, Transport.future (B i) := by
      rintro (i | j)
      · exact hG i
      · exact Transport.future_flat (D j)
    have hlaw := Flat.joint_noise_mild G D hN ha hb hβ h ((Flat.weak_iff ha hb hβ h).mp hl) hX
    have hm (n : ℕ) (i : I ⊕ K) : Measurable (Sum.elim (fun i => X i n)
        (fun j => (D j).fluctuation (N n) (α n) (β n)) i) := by
      cases i with
      | inl i => exact (hX i n).meas
      | inr j => exact fluctuation_meas (D j) (N n) (α n) (β n)
    have hw : Joint.vector (Sum.elim (fun i => Coupled.W (G i)) (fun j => Coupled.output 0 (D j))) =
        Joint.vector fun i => Coupled.W (B i) := by
      funext ω
      ext i
      cases i with
      | inl i => rfl
      | inr j =>
        change Coupled.output 0 (D j) ω = Coupled.W (D j).data.o.asTest ω
        rw [Coupled.output, Positive.variance_zero,sub_self,Real.sqrt_zero,zero_mul,add_zero]
    rw [hw]
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n => (Joint.vector_meas (hm n)).aemeasurable)
      (Joint.vector_meas (fun i => Coupled.W_meas (B i))).aemeasurable ?_
    intro r
    rw [Coupled.W_joint_law B hs]
    have hr := hlaw.tendsto_charFun r
    rw [Measure.map_id] at hr
    refine hr.congr fun n => ?_
    apply congrArg (fun μ => charFun μ r)
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr (fun j => Flat.tested_mild_eq (D j)
      (hN n) (ha n) (hβ n).le)] with ω he
    ext i
    cases i with
    | inl i => rfl
    | inr j => exact (he j).symm
  · exact vector hN ha hb hβ h ⟨h₀,hg₀.2⟩ hl G hG D X hX

end NonlinearEW.CoupledLaw
