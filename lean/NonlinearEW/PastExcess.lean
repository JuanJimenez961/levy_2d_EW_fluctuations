import NonlinearEW.PastMarks

/-! The excess of the tested spatial density over a fixed height, restricted
to times at which the past fluctuation is bounded. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe) {H R : ℝ}

def psi (D : Flat.Probe) (α β a : ℝ) (m : Compensator.Env 2) (q : SpaceTime 2) :=
  D.phi q * pre α β a q m

def excess (D : Flat.Probe) (α β a H R : ℝ) (m : Compensator.Env 2) (q : SpaceTime 2) :=
  if |before α (flowJump D α β a) q.1 m| ≤ R then
    psi D α β a m q - min (psi D α β a m q) H else 0

lemma phi_nn (hn : ∀ x, 0 ≤ D.h x) (q : SpaceTime 2) : 0 ≤ D.phi q := by
  rw [Flat.Probe.phi]
  split
  · exact evolve_nn hn _ _
  · exact le_rfl

lemma psi_nn (hn : ∀ x, 0 ≤ D.h x) (α β a : ℝ) (m : Compensator.Env 2) (q : SpaceTime 2) :
    0 ≤ psi D α β a m q :=
  mul_nonneg (phi_nn D hn _) ENNReal.toReal_nonneg

lemma excess_nn (α β a H R : ℝ) (m : Compensator.Env 2) (q : SpaceTime 2) :
    0 ≤ excess D α β a H R m q := by
  rw [excess]
  split
  · exact sub_nonneg.mpr (min_le_left _ _)
  exact le_rfl

lemma excess_le (hn : ∀ x, 0 ≤ D.h x) (hH : 0 ≤ H) (α β a R : ℝ)
    (m : Compensator.Env 2) (q : SpaceTime 2) :
    excess D α β a H R m q ≤ psi D α β a m q := by
  have hs := psi_nn D hn α β a m q
  rw [excess]
  split
  · exact sub_le_self _ (le_min hs hH)
  exact hs

omit [IsSFiniteKernel N] in
lemma psi_meas (N : Kernel Ω (Jump 2)) (α β a : ℝ) :
    Measurable fun u : Ω × SpaceTime 2 => psi D α β a (N u.1) u.2 := by
  have h : Measurable D.phi := by rw [← D.kernel]; exact D.data.o.asTest.meas
  have h' := (pre_meas α β a).comp (show Measurable
    (fun u : Ω × SpaceTime 2 => (u.2,N u.1)) from measurable_snd.prodMk (N.measurable.comp measurable_fst))
  simp only [uncurry, Function.comp_def] at h'
  unfold psi
  exact (h.comp measurable_snd).mul h'

omit [IsSFiniteKernel N] in
lemma excess_meas (N : Kernel Ω (Jump 2)) (α β a H R : ℝ) :
    Measurable fun u : Ω × SpaceTime 2 => excess D α β a H R (N u.1) u.2 := by
  have h := psi_meas D N α β a
  have hu : Measurable (fun u : Ω × SpaceTime 2 => before α (flowJump D α β a) u.2.1 (N u.1)) :=
    by
      simpa only [uncurry,Function.comp_def] using (before_meas α (flowJump_meas D α β a)).comp
        (show Measurable (fun u : Ω × SpaceTime 2 => (u.2.1,N u.1)) from
          measurable_snd.fst.prodMk (N.measurable.comp measurable_fst))
  unfold excess
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)
    (h.sub (h.min measurable_const)) measurable_const

theorem psi_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) :
    Integrable (fun u : Ω × SpaceTime 2 => psi D α β a (N u.1) u.2) (P.prod volume) := by
  refine ⟨(psi_meas D N α β a).aestronglyMeasurable,?_⟩
  have hi : Integrable D.phi := by rw [← D.kernel]; exact D.data.o.asTest.int
  rw [hasFiniteIntegral_iff_eNorm,lintegral_prod_symm _ (psi_meas D N α β a).eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun q => ?_) hi.2
  by_cases hq : 0 ≤ q.1
  · simp only [psi,eNorm_mul,lintegral_const_mul' _ _ eNorm_ne_top]
    exact mul_le_of_le_one_right' (pre_mean hN hα hβ ha q hq)
  simp [psi,Flat.Probe.phi,show ¬0 < q.1 from fun h => hq h.le]

theorem excess_int (hn : ∀ x, 0 ≤ D.h x) (hH : 0 ≤ H) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (R : ℝ) :
    Integrable (fun u : Ω × SpaceTime 2 => excess D α β a H R (N u.1) u.2) (P.prod volume) := by
  refine (psi_int D hN hα hβ ha).mono' (excess_meas D N α β a H R).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (excess_nn D _ _ _ _ _ _ _)]
  exact excess_le D hn hH α β a R _ _

lemma jump_eq (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a)
    (m : Compensator.Env 2) (z : Jump 2) (hz : a < z.2.2) :
    flowJump D α β a z m = (noiseScale α * z.2.2) * psi D α β a m (z.1,z.2.1) := by
  have hp : 0 < z.2.2 := ha.trans hz
  have he : β / fluctScale α β = noiseScale α := normalized_coupling hα h₂ hβ
  simp only [flowJump,testedLink,psi,Flat.Probe.phi,mem_Ioo,weightTop,indicator_of_mem
    (show z.2.2 ∈ Ioi a from hz), ENNReal.toReal_ofReal (mul_pos hβ hp).le,← he]
  split <;> ring

lemma compensated_tail (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ Stein.cutoff α / H)
    (N : Kernel Ω (Jump 2)) (ω : Ω) (z : Jump 2) :
    Stein.product (excess D α β a H R (N ω)) (layer α a H) z * H ≤
      2 * Root.cost R * Root.weight α D.t N (flowJump D α β a) (ω,z) := by
  have hnn := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (Root.cost_pos hR.le).le)
    (Root.weight_nn (α:=α) (t:=D.t) (N:=N) (j:=flowJump D α β a) (ω,z))
  rw [Stein.product,layer_eq ha hb]
  by_cases h : z.2.2 ∈ Ioc a (Stein.cutoff α / H)
  swap
  · simpa only [ite_eq_right h,mul_zero,zero_mul] using hnn
  rw [ite_eq_left h,excess]
  split
  swap
  · rw [zero_mul,zero_mul]; exact hnn
  rename_i hx
  by_cases ht : z.1 ∈ Ioo 0 D.t
  swap
  · simp only [psi,Flat.Probe.phi,ite_eq_right ht,zero_mul,min_eq_left hH.le,sub_zero]
    exact hnn
  rw [Root.weight,Smooth.gain_eq,ite_eq_left (Ioo_subset_Ioc_self ht),
    jump_eq D hα h₂ hβ ha _ z h.1]
  have hs := noiseScale_pos hα h₂
  refine curvature_linear hx hH (psi_nn D hn _ _ _ _ _) (mul_nonneg hs.le (ha.trans h.1).le) ?_
  rw [mul_assoc]
  exact (le_div_iff₀' hs).mp (by rw [one_div]; exact (le_div_iff₀ hH).mp h.2)

end NonlinearEW.Compensator
