import NonlinearEW.PastSpace

/-! Removing the lower cutoff in a clipped spacetime average.
The heat mean is an integrable dominating function on the whole plane. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe) {H R : ℝ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
  (hn : ∀ x, 0 ≤ D.h x) (hH : 0 < H) (hR : 0 < R)

def clipped (D : Flat.Probe) (N : Kernel Ω (Jump 2)) (P : Measure Ω) (α β H : ℝ)
    (q : SpaceTime 2) := ∫ ω, min (D.phi q * Profile.flat.full N α β q ω) H ∂P

include hn hH in
lemma min_int {X : Ω → ℝ} (q : SpaceTime 2) (hx : Measurable X) (h0 : ∀ ω, 0 ≤ X ω) :
    Integrable (fun ω => min (D.phi q * X ω) H) P := by
  refine (integrable_const H).mono'
    (((measurable_const.mul hx).min measurable_const).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (mul_nonneg (phi_nn D hn q) (h0 ω)) hH.le)]
  exact min_le_right _ _

include hn hH in
lemma min_bound {X : Ω → ℝ} (q : SpaceTime 2) (hx : Measurable X) (h0 : ∀ ω, 0 ≤ X ω)
    (hi : Integrable X P) (hm : ∫ ω, X ω ∂P = 1) :
    ‖∫ ω, min (D.phi q * X ω) H ∂P‖ ≤ D.phi q := by
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun ω =>
    le_min (mul_nonneg (phi_nn D hn q) (h0 ω)) hH.le)]
  have he := integral_mono (min_int D hn hH q hx h0) (hi.const_mul (D.phi q))
    (fun ω => min_le_left _ _)
  rw [integral_const_mul,hm,mul_one] at he
  exact he

include hN hα h₂ hβ hn hH in
lemma clipped_bound (q : SpaceTime 2) : ‖clipped D N P α β H q‖ ≤ D.phi q := by
  by_cases ht : 0 ≤ q.1
  · exact min_bound D hn hH q (Profile.flat.full_at q) (Profile.flat.full_nonneg q)
      (Profile.flat.full_int hN hα hβ.le ht)
      ((Profile.flat.full_mean hN hα h₂ hβ.le ht).trans ENNReal.toReal_one)
  simp [clipped,Flat.Probe.phi,show ¬0 < q.1 from fun h => ht h.le,min_eq_left hH.le]

omit [IsProbabilityMeasure P] in
lemma clipped_meas (P : Measure Ω) [IsProbabilityMeasure P] (N : Kernel Ω (Jump 2))
    [IsSFiniteKernel N] (α β H : ℝ) : Measurable (clipped D N P α β H) := by
  have hf : Measurable D.phi := by rw [← D.kernel]; exact D.data.o.asTest.meas
  have h := ((hf.comp (measurable_fst (β:=Ω))).mul
    (Profile.flat.full_meas (N:=N) (α:=α) (β:=β))).min (measurable_const (a:=H))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

include hN hα hβ hn hH in
lemma clip_bound (k : ℕ) (q : SpaceTime 2) :
    ‖∫ ω, clip D α β (invLevel k) H (N ω) q ∂P‖ ≤ D.phi q := by
  by_cases ht : 0 ≤ q.1
  · have he : ∀ᵐ ω ∂P, clip D α β (invLevel k) H (N ω) q =
        min (D.phi q * Profile.flat.step N α β q k ω) H := by
      filter_upwards [ae_finitize_eq hN] with ω hf
      simp only [clip,psi,pre,profileVersion,hf,Profile.step,Profile.top]
    rw [integral_congr_ae he]
    exact min_bound D hn hH q (Profile.flat.top_at q).ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) (Profile.flat.step_int hN hα hβ.le ht k)
      ((Profile.flat.step_mean hN hα hβ.le ht k).trans ENNReal.toReal_one)
  simp [clip,psi,Flat.Probe.phi,show ¬0 < q.1 from fun h => ht h.le,min_eq_left hH.le]

include hN hα hβ hn hH in
lemma clip_point (q : SpaceTime 2) :
    Tendsto (fun k => ∫ ω, clip D α β (invLevel k) H (N ω) q ∂P)
      atTop (𝓝 (clipped D N P α β H q)) := by
  by_cases ht : 0 ≤ q.1
  swap
  · simp [clip,clipped,psi,Flat.Probe.phi,show ¬0 < q.1 from fun h => ht h.le,min_eq_left hH.le]
  unfold clipped
  refine tendsto_integral_of_dominated_convergence (fun _ => H) (fun k => ?_)
    (integrable_const H) (fun k => ae_of_all _ fun ω => ?_) ?_
  · exact (((psi_meas D N α β (invLevel k)).comp (measurable_id.prodMk
      (measurable_const (a:=q)))).min measurable_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs,clip,abs_of_nonneg (le_min (psi_nn D hn _ _ _ _ _) hH.le)]
    exact min_le_right _ _
  filter_upwards [ae_finitize_eq hN, Profile.flat.step_ae hN hα hβ.le ht] with ω hf hu
  simpa only [clip,psi,pre,profileVersion,hf,Profile.step,Profile.top] using
    (hu.const_mul (D.phi q)).min (tendsto_const_nhds (x:=H))

include hN hα hβ hn hH in
theorem clip_limit :
    Tendsto (fun k => ∫ ω, ∫ q, clip D α β (invLevel k) H (N ω) q ∂volume ∂P)
      atTop (𝓝 (∫ q, clipped D N P α β H q)) := by
  have hi : Integrable D.phi := by rw [← D.kernel]; exact D.data.o.asTest.int
  have h := tendsto_integral_of_dominated_convergence D.phi (F:=fun k q =>
    ∫ ω, clip D α β (invLevel k) H (N ω) q ∂P)
    (fun k => (clip_int D hN hα hβ hn hH (invLevel_pos k)).integral_prod_right.aestronglyMeasurable)
    hi (fun k => ae_of_all _ (clip_bound D hN hα hβ hn hH k))
    (ae_of_all _ (clip_point D hN hα hβ hn hH))
  exact h.congr (fun k => (integral_integral_swap
    (f:=fun ω q => clip D α β (invLevel k) H (N ω) q)
      (clip_int D hN hα hβ hn hH (invLevel_pos k))).symm)

end NonlinearEW.Compensator
