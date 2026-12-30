import NonlinearEW.SobolevSquareDensity

/-!
# Gluing local densities and the L² endpoint equivalences
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

open scoped Distributions
open TopologicalSpace
variable {s : ℝ}
variable {u : DistributionOn E} {g : ℕ → E → ℂ}

lemma link_density
    (hg : ∀ n, MemLp (g n) 2 volume)
    (he : ∀ n (ψ : 𝓢(E,ℂ)), u (productTest (window E n) ψ) = ∫ x, ψ x * g n x)
    (j : ℕ) : ∀ᵐ x, g j x = (window E j).val x • g (j+1) x := by
  obtain ⟨C,hC⟩ := (window E j).smooth.continuous.bounded_above_of_compact_support
    (window E j).compact
  have hφ : MemLp (window E j).val ∞ volume :=
    memLp_top_of_bound (window E j).smooth.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  have hi : MemLp ((window E j).val • g (j+1)) 2 volume := hφ.smul (hg (j+1))
  apply ae_eq_of_integral_contDiff_smul_eq ((hg j).locallyIntegrable (by norm_num))
    (hi.locallyIntegrable (by norm_num))
  intro f hf hc
  let ψ := (show HasCompactSupport (Complex.ofRealCLM ∘ f) from hc.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  have hh : productTest (window E j) ψ =
      productTest (window E (j+1)) ((window E j).times ψ) := by
    apply TestFunction.ext
    intro x
    rw [productTest_apply,productTest_apply,Cutoff.times_apply,←mul_smul,mul_comm,window_absorb]
  have h₁ := he j ψ
  rw [hh,he] at h₁
  change (∫ x, f x • g j x) = ∫ x, f x • ((window E j).val x • g (j+1) x)
  simp only [Complex.real_smul]
  rw [show (fun x => Complex.ofReal (f x) * g j x) = (fun x => ψ x * g j x) from rfl,←h₁]
  apply integral_congr_ae
  filter_upwards with x
  rw [Cutoff.times_apply,Complex.real_smul]
  change (↑((window E j).val x) * ↑(f x)) * g (j+1) x = _
  ring

lemma eventually_density
    (h : ∀ j, ∀ᵐ x, g j x = (window E j).val x • g (j+1) x) :
    ∀ᵐ x, ∀ m : ℕ, ‖x‖ ≤ (m:ℝ) → g m x = g ⌈‖x‖⌉₊ x := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro m hm
  have hle := Nat.ceil_le.mpr hm
  induction m,hle using Nat.le_induction with
  | base => rfl
  | succ m hprev ih =>
    have hh : ‖x‖ ≤ (m:ℝ) := Nat.ceil_le.mp hprev
    rw [←ih hh,hx m,window_one _ (by linarith),one_smul]

theorem squareLocal_iff_windows (u : DistributionOn E) :
    SquareLocal u ↔ ∀ j, SquareDensity u (window E j) := by
  refine ⟨fun h j => h.cutoff _,fun h => ?_⟩
  choose g hg he using h
  have ha := eventually_density (link_density hg he)
  refine ⟨fun x => g ⌈‖x‖⌉₊ x,fun K hK => ?_,fun ψ => ?_⟩
  · obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨j,hj⟩ := exists_nat_ge R
    exact ((hg j).restrict K).ae_eq ((ae_restrict_iff' hK.measurableSet).mpr
      (ha.mono fun x hx hKx => hx j ((hR x hKx).trans hj)))
  obtain ⟨R,hR⟩ := (TestFunctionClass.map_hasCompactSupport ψ).isCompact.isBounded.exists_norm_le
  obtain ⟨j,hj⟩ := exists_nat_ge R
  have hw : productTest (window E j) (compact ψ).val = ψ := by
    apply TestFunction.ext
    intro x
    rw [productTest_apply]
    change (window E j).val x • ψ x = _
    by_cases hx : ψ x = 0
    · rw [hx,smul_zero]
    rw [window_one j ((hR x (subset_tsupport _ hx)).trans (by linarith)),one_smul]
  have hh := he j (compact ψ).val
  rw [hw] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  change ψ x * g j x = ψ x * _
  by_cases hψ : ψ x = 0
  · rw [hψ,zero_mul,zero_mul]
  rw [hx j ((hR x (subset_tsupport _ hψ)).trans hj)]

theorem squareLocal_iff_cutoffs (u : DistributionOn E) :
    SquareLocal u ↔ ∀ φ, SquareDensity u φ :=
  ⟨fun h => h.cutoff,fun h => (squareLocal_iff_windows _).mpr fun _ => h _⟩

theorem squareLocal_iff_zero (u : DistributionOn E) :
    SquareLocal u ↔ ∃ v : Local E 0, distribution v = u :=
  (squareLocal_iff_cutoffs _).trans (squareDensity_zero _)

end Multiplier
end NonlinearEW.Sobolev
