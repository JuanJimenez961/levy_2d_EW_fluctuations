import NonlinearEW.SobolevSchwartzDensity

/-!
# Smooth compactly supported multipliers on each H⁻ʳ
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

lemma multiplied_exists (hr : 0 ≤ r) (φ : Cutoff E) (u : H^{-r}(E)) :
    ∃ v : H^{-r}(E), v.toDistr = φ.multiply u.toDistr ∧ ‖v‖ ≤ size r φ * ‖u‖ := by
  obtain ⟨f,ht⟩ := approximate hr u
  let v (n : ℕ) := includeSchwartz hr (φ.times (f n))
  have hc : CauchySeq v := by
    have hs := size_nonneg r φ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/(size r φ+1)) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have hh := (lt_div_iff₀ (by positivity : 0 < size r φ+1)).mp (hN m hm n hn)
    rw [mul_comm] at hh
    exact (included_dist hr φ (f m) (f n)).trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt hh)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w,?_,le_of_tendsto_of_tendsto hw.norm (ht.norm.const_mul _) ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((continuous_toDistr _).tendsto _).comp hw)
      ((φ.continuous_multiply.tendsto _).comp (((continuous_toDistr _).tendsto _).comp ht))
      (Eventually.of_forall fun n => included_mul hr φ (f n))
  · exact Eventually.of_forall fun n =>
      multiplier_norm hr φ (included hr (f n)) (included hr _)

def opLinear (hr : 0 ≤ r) (φ : Cutoff E) : H^{-r}(E) →ₗ[ℂ] H^{-r}(E) where
  toFun x := (multiplied_exists hr φ x).choose
  map_add' x y := by
    apply BesselPotentialSpace.ext
    rw [(multiplied_exists hr φ (x+y)).choose_spec.1,BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_add,(multiplied_exists hr φ x).choose_spec.1,
      (multiplied_exists hr φ y).choose_spec.1]
    exact map_add (smulLeftCLM ℂ (fun z => Complex.ofReal (φ.val z))) _ _
  map_smul' a x := by
    apply BesselPotentialSpace.ext
    rw [(multiplied_exists hr φ (a • x)).choose_spec.1,BesselPotentialSpace.toDistr_smul,
      BesselPotentialSpace.toDistr_smul,(multiplied_exists hr φ x).choose_spec.1]
    exact map_smul (smulLeftCLM ℂ (fun z => Complex.ofReal (φ.val z))) _ _

def op (hr : 0 ≤ r) (φ : Cutoff E) : H^{-r}(E) →L[ℂ] H^{-r}(E) :=
  (opLinear hr φ).mkContinuous (size r φ) (fun x => (multiplied_exists hr φ x).choose_spec.2)

@[simp] theorem op_toDistr (hr : 0 ≤ r) (φ : Cutoff E) (x : H^{-r}(E)) :
    (op hr φ x).toDistr = φ.multiply x.toDistr :=
  (multiplied_exists hr φ x).choose_spec.1

theorem op_bound (hr : 0 ≤ r) (φ : Cutoff E) (x : H^{-r}(E)) :
    ‖op hr φ x‖ ≤ size r φ * ‖x‖ :=
  (multiplied_exists hr φ x).choose_spec.2

end Multiplier
end NonlinearEW.Sobolev
