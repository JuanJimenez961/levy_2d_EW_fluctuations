import NonlinearEW.OrderedChaos

/-!
# Stochastic Fubini for ordered compensated integrals

The parameter space may have infinite measure. Absolute first-moment
bounds on the kernels suffice, both at a single level and for series.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {K : ℕ → Path X → ℝ} {H : Env X → ℝ} {B : ℝ}
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {f : Y → Path X → ℝ} {L : ℕ → Y → Path X → ℝ}

theorem measurable_I_product (hf : Measurable (uncurry f)) (k : ℕ) (t : ℝ)
    {A : Type*} [MeasurableSpace A] {m : A → Env X} (hm : Measurable m) :
    Measurable (uncurry fun y a => I μ k t (f y) (m a)) :=
  measurable_I_param (μ:=μ) (f:=fun u : Y × A => f u.1) k measurable_const
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)) (hm.comp measurable_snd)

omit [SFinite ν] in
theorem I_product_first (hN : SatisfiesMecke N P μ) (hf : Measurable (uncurry f))
    (k : ℕ) (t : ℝ) :
    (∫⁻ u : Y × Ω, ‖I μ k t (f u.1) (N u.2)‖ₑ ∂ν.prod P) ≤
      2^k * ∫⁻ u, ‖f u.1 u.2‖ₑ ∂ν.prod (simplex μ k t) := by
  have hm := measurable_I_product (μ:=μ) hf k t N.measurable
  change (∫⁻ u : Y × Ω, ‖uncurry (fun y a => I μ k t (f y) (N a)) u‖ₑ ∂ν.prod P) ≤
    2^k * ∫⁻ u, ‖uncurry f u‖ₑ ∂ν.prod (simplex μ k t)
  rw [lintegral_prod _ hm.eNorm.aemeasurable,lintegral_prod _ hf.eNorm.aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  apply lintegral_mono
  intro y
  exact I_first (F:=f y) hN k t (hf.comp (measurable_const.prodMk measurable_id))

omit [SFinite ν] in
theorem I_product_integrable (hN : SatisfiesMecke N P μ) (hf : Measurable (uncurry f))
    (hi : Integrable (uncurry f) (ν.prod (simplex μ k t))) :
    Integrable (uncurry fun y ω => I μ k t (f y) (N ω)) (ν.prod P) :=
  ⟨(measurable_I_product hf k t N.measurable).aestronglyMeasurable,
    (I_product_first hN hf k t).trans_lt
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hi.2.ne).lt_top⟩

/-- Move a deterministic integral through one order of compensated integration. -/
theorem I_fubini (hN : SatisfiesMecke N P μ) (hf : Measurable (uncurry f))
    (hi : Integrable (uncurry f) (ν.prod (simplex μ k t))) :
    (fun ω => I μ k t (fun p => ∫ y, f y p ∂ν) (N ω)) =ᵐ[P]
      fun ω => ∫ y, I μ k t (f y) (N ω) ∂ν := by
  let r := fun p => ∫ y, f y p ∂ν
  have hm : Measurable r := hf.stronglyMeasurable.integral_prod_left.measurable
  have hg : Measurable (fun m => ∫ y, I μ k t (f y) m ∂ν) :=
    (measurable_I_product hf k t measurable_id).stronglyMeasurable.integral_prod_left.measurable
  have hj := I_product_integrable hN hf hi
  refine observable_ext (f:=I μ k t r) (g:=fun m => ∫ y, I μ k t (f y) m ∂ν)
    (measurable_I hm) hg (I_integrable hN hm hi.integral_prod_right) hj.integral_prod_right ?_
  intro H hH hb
  let V := expectedD N P H (Finset.range k)
  have hV : Measurable V := measurable_expectedD hH _
  have hV' : Integrable (uncurry fun y p => f y p * V p) (ν.prod (simplex μ k t)) :=
    hi.mul_bdd (hV.comp measurable_snd).aestronglyMeasurable
      (c:=2^(Finset.range k).card * (1:ℝ)) (ae_of_all _ fun u => expectedD_bound hb _ _)
  have hG : Integrable (uncurry fun y ω => I μ k t (f y) (N ω) * H (N ω)) (ν.prod P) :=
    hj.mul_bdd ((hH.comp N.measurable).comp measurable_snd).aestronglyMeasurable
      (c:=1) (ae_of_all _ fun _ => hb _)
  rw [duality hN hm hi.integral_prod_right hH hb]
  unfold r
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hV',← integral_integral_swap hG]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with y hy
  exact (duality hN (hf.comp (measurable_const.prodMk measurable_id)) hy hH hb).symm

lemma ae_fubini_tsum {f : ℕ → Y → Ω → ℝ}
    (hm : ∀ n, Measurable (uncurry (f n)))
    (hs : (∑' n, ∫⁻ u, ‖f n u.1 u.2‖ₑ ∂ν.prod P) ≠ ∞) :
    ∀ᵐ ω ∂P, (∑' n, ∫ y, f n y ω ∂ν) = ∫ y, ∑' n, f n y ω ∂ν := by
  let g := fun n ω => ∫⁻ y, ‖f n y ω‖ₑ ∂ν
  have mg (n) : Measurable (g n) := (hm n).eNorm.lintegral_prod_left'
  have he : (∫⁻ ω, ∑' n, g n ω ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (mg n).aemeasurable)]
    refine Eq.trans_ne (tsum_congr ?_) hs
    intro n
    exact (lintegral_prod_symm _ (hm n).eNorm.aemeasurable).symm
  filter_upwards [ae_lt_top (Measurable.tsum mg) he] with ω hw
  exact (integral_tsum (f:=fun n y => f n y ω) (fun n =>
    ((hm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hw.ne).symm

/-- The corresponding Fubini identity for the entire series. -/
theorem chaos_fubini (hN : SatisfiesMecke N P μ) (hm : ∀ n, Measurable (uncurry (L n)))
    (hs : (∑' n, 2^n * ∫⁻ u, ‖L n u.1 u.2‖ₑ ∂ν.prod (simplex μ n t)) ≠ ∞) :
    (fun ω => chaos μ t (fun n p => ∫ y, L n y p ∂ν) (N ω)) =ᵐ[P]
      fun ω => ∫ y, chaos μ t (fun n => L n y) (N ω) ∂ν := by
  have hi (n) : Integrable (uncurry (L n)) (ν.prod (simplex μ n t)) := by
    refine ⟨(hm n).aestronglyMeasurable,lt_of_le_of_lt ?_ hs.lt_top⟩
    refine le_trans ?_ (le_tsum _ n)
    exact le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num : (1:ℝ≥0∞) ≤ 2))
  let f := fun n y ω => I μ n t (L n y) (N ω)
  have hf (n) : Measurable (uncurry (f n)) := measurable_I_product (hm n) n t N.measurable
  have hj : (∑' n, ∫⁻ u, ‖f n u.1 u.2‖ₑ ∂ν.prod P) ≠ ∞ :=
    ne_top_of_le_ne_top hs (tsum_le_tsum fun n => I_product_first hN (hm n) n t)
  filter_upwards [ae_all_iff.mpr (fun n => I_fubini hN (hm n) (hi n)),ae_fubini_tsum hf hj]
    with ω he he'
  exact (tsum_congr he).trans he'

end NonlinearEW.Ordered
