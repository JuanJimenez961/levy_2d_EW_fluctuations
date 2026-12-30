import NonlinearEW.Fubini

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Profile
variable (m : Profile)


abbrev Z := Atom (Space 2)

variable (g : Space 2 → ℝ) (t β a : ℝ)

def integrand (p : Space 2 × Z) :=
  g p.1 * m.firstLink (weightTop β a) (t,p.1) p.2 0

theorem integrand_meas (hg : Measurable g) :
    Measurable (m.integrand g t β a) := by
  have hm := (measurable_link heat _ 0 measurable_heat (measurable_weightTop β a)).comp
    (show Measurable (fun p : Space 2 × Z => ((t,p.1),p.2)) by fun_prop)
  have he := m.real_meas.comp
    (show Measurable (fun p : Space 2 × Z => (p.2.1,p.2.2.1)) by fun_prop)
  exact (hg.comp measurable_fst).mul (hm.ennreal_toReal.mul he)

variable {g t β a}

theorem integrand_int (hg : Measurable g) (hi : Integrable g) (ht : 0<t)
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) :
    Integrable (m.integrand g t β a) (volume.prod (intensity 2 α)) := by
  have hc : ENNReal.ofReal (massTop α β a) * ENNReal.ofReal m.size *
      ENNReal.ofReal t ≠ ∞ := ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine (spatial_bound (m.integrand_meas _ _ _ _ hg) hi hc ?_).1
  intro x
  have h := first_mass (P:=Measure.dirac ()) (N:=0) m
    (measurable_weightTop β a) (lintegral_weightTop hα hβ ha) (t,x)
  simp only [zero_apply, lintegral_const, measure_univ, mul_one] at h
  simp only [integrand,eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  exact mul_le_mul' le_rfl (h.trans (mul_le_mul' (mul_le_mul' le_rfl
    (m.bound (t,x) ht.le)) le_rfl))

def firstAverage (m : Profile) (g : Space 2 → ℝ) (t α β a : ℝ) (n : Env) (x : Space 2) :=
  g x * m.first α (weightTop β a) n (t,x)

def firstKernel (m : Profile) (g : Space 2 → ℝ) (t : ℝ) (q : SpaceTime 2) :=
  if q.1 ∈ Ioo 0 t then m.real q * evolve g (t-q.1) q.2 else 0

theorem spatial_integral (g : Space 2 → ℝ) (t : ℝ) (hβ : 0≤β) (ha : 0<a) (z : Z) :
    ∫ x, m.integrand g t β a (x,z) = β * markAmplitude (m.firstKernel g t) (Ioi a) z := by
  have hw : (weightTop β a z.2.2).toReal = β * (Ioi a).indicator id z.2.2 := by
    by_cases hz : z.2.2 ∈ Ioi a
    · rw [weightTop,indicator_of_mem hz, indicator_of_mem hz,
        ENNReal.toReal_ofReal (mul_nonneg hβ (ha.trans hz).le), id_eq]
    · simp [weightTop, indicator_of_notMem hz]
  by_cases hs : 0 < z.1 ∧ z.1 < t
  · simp only [integrand,firstLink,fieldLink,link,ite_eq_left hs,ENNReal.toReal_mul,
      hw, markAmplitude,firstKernel,mem_Ioo, evolve]
    rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [density_symm (t-z.1) z.2.1 x]
    unfold density
    ring
  · simp [integrand,firstLink,fieldLink,link,hs,markAmplitude,firstKernel]


theorem average_meas (α β a t : ℝ) (hg : Measurable g) (N : Kernel Ω Z)
    [IsSFiniteKernel N] :
    Measurable (fun p : Space 2 × Ω => m.firstAverage g t α β a (N p.2) p.1) := by
  let J := fun (p : Space 2 × Ω) (z : Z) => m.integrand g t β a (p.1,z)
  have hm : Measurable (uncurry J) :=
    (m.integrand_meas g t β a hg).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h₁ := hm.stronglyMeasurable.integral_kernel_prod_right
    (κ:=N.comap Prod.snd measurable_snd) (f:=J)
  have h₂ := hm.stronglyMeasurable.integral_prod_right' (ν:=intensity 2 α)
  convert (h₁.measurable.sub h₂.measurable) using 1
  funext p
  simp only [J,uncurry,integrand,Kernel.comap_apply,integral_const_mul, firstAverage,
    first,compInt,mul_sub]
  rfl

theorem push {ν : Env} [SFinite ν] (hβ : 0≤β) (ha : 0<a)
    (h : Integrable (m.integrand g t β a) (volume.prod ν)) :
    (∫ x, ∫ z, m.integrand g t β a (x,z) ∂ν) =
      β * ∫ z, markAmplitude (m.firstKernel g t) (Ioi a) z ∂ν := by
  rw [integral_integral_swap (f:=fun x z => m.integrand g t β a (x,z)) h]
  simp_rw [m.spatial_integral g t hβ ha]
  exact integral_const_mul _ _

theorem average (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0≤β) (ha : 0<a) (ht : 0<t) (hg : Measurable g) (hi : Integrable g) :
    ∀ᵐ ω ∂P, Integrable (m.firstAverage g t α β a (N ω)) ∧
      ∫ x, m.firstAverage g t α β a (N ω) x =
        β * detMarkIntegral α (m.firstKernel g t) (Ioi a) (N ω) := by
  have hint := m.integrand_int hg hi ht hα hβ ha
  filter_upwards [campbell_prod hN (m.integrand_meas g t β a hg) hint] with ω hω
  have he : m.firstAverage g t α β a (N ω) =
      fun x => (∫ z, m.integrand g t β a (x,z) ∂N ω) -
        (∫ z, m.integrand g t β a (x,z) ∂intensity 2 α) := by
    funext x
    simp only [firstAverage,first,compInt, integrand,integral_const_mul,mul_sub]
    rfl
  rw [he]
  refine ⟨hω.integral_prod_left.sub hint.integral_prod_left, ?_⟩
  rw [integral_sub hω.integral_prod_left hint.integral_prod_left, m.push hβ ha hω,
    m.push hβ ha hint, ← mul_sub]
  rfl

end Profile
end White
end NonlinearEW
