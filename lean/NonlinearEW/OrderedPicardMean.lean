import NonlinearEW.OrderedPicard

/-!
# A deterministic recursion for the means of the positive iterates
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits)
attribute [local irreducible] sol finitize
variable {X : Type} [MeasurableSpace X]
  {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞}
  {s t c T r : ℝ} {n : ℕ} {p : Path X}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {μ : Measure (Atom X)} [SigmaFinite μ]
attribute [local irreducible] BK solK
variable {lam : Measure X} {A : ℝ≥0∞} {θ : ℝ} {q z : ℝ × X}
variable [SFinite lam]

lemma swap_space_time {F : (ℝ × X) × Ω → ℝ≥0∞} (hF : Measurable F)
    (s t : ℝ) :
    (∫⁻ ω, (∫⁻ r in Ioo s t, ∫⁻ v, F ((r,v),ω) ∂lam) ∂P) =
      ∫⁻ r in Ioo s t, ∫⁻ v, ∫⁻ ω, F ((r,v),ω) ∂P ∂lam := by
  let ν := ((volume : Measure ℝ).restrict (Ioo s t)).prod lam
  have he (ω : Ω) : (∫⁻ r in Ioo s t, ∫⁻ v, F ((r,v),ω) ∂lam) =
      ∫⁻ z, F (z,ω) ∂ν :=
    (lintegral_prod _ ((hF.comp (measurable_id.prodMk measurable_const)).aemeasurable)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (f:=fun ω z => F (z,ω)) (hF.comp measurable_swap).aemeasurable]
  exact lintegral_prod _ (Measurable.lintegral_prod_right' hF).aemeasurable

theorem BK_mean_succ (hN : SatisfiesMecke N P μ)
    (hρ : Measurable fun q : ℝ × X × X => ρ q.1 q.2.1 q.2.2)
    (hw : Measurable w) (hg : Measurable g) (n : ℕ) (q : ℝ × X) :
    (∫⁻ ω, BK ρ w s g lam c θ A (N ω) (n+1) q ∂P) =
      (∫⁻ ω, sol ρ w s g c (N ω) q ^ (1+θ) ∂P) +
      A * ∫⁻ r in Ioo s q.1, ∫⁻ v,
        (∫⁻ ω, solK ρ w c (N ω) (r,v) q ^ (1+θ) ∂P) *
        (∫⁻ ω, BK ρ w s g lam c θ A (N ω) n (r,v) ∂P) ∂lam := by
  let F := fun u : (ℝ × X) × Ω => solK ρ w c (N u.2) u.1 q ^ (1+θ) *
    BK ρ w s g lam c θ A (N u.2) n u.1
  have hm : Measurable F :=
    (((measurable_solK_kernel ρ w hρ hw c N).comp
      (show Measurable (fun u : (ℝ × X) × Ω => ((u.1,q),u.2)) by fun_prop)).pow_const _).mul
        (measurable_BK_kernel _ _ _ _ (lam:=lam) hρ hw hg _ _ _ _ _)
  have hi := measurable_lintegral_Ioo_lintegral (lam:=lam) s (T:=fun _ : Ω => q.1)
    measurable_const hm
  have hs : Measurable (fun ω => sol ρ w s g c (N ω) q) :=
    (measurable_sol_kernel _ _ _ _ hρ hw hg c N).comp
      ((measurable_const (a:=q)).prodMk measurable_id)
  have he (ω) : BK ρ w s g lam c θ A (N ω) (n+1) q =
      sol ρ w s g c (N ω) q ^ (1+θ) + A * ∫⁻ r in Ioo s q.1, ∫⁻ v, F ((r,v),ω) ∂lam :=
    BK_succ _ _ _ _ _ _ _ _ _ _
  rw [lintegral_congr he,lintegral_add_left (hs.pow_const _),lintegral_const_mul _ hi,
    swap_space_time hm]
  refine congrArg (_ + A * ·) (lintegral_congr fun r => lintegral_congr fun v => ?_)
  exact BK_factor hN hρ hw hg

end NonlinearEW.Ordered
