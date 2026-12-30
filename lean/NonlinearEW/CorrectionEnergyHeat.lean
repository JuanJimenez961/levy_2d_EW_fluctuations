import NonlinearEW.CorrectionEnergyMarks
import NonlinearEW.OrderedGaussian

/-!
# Spatial integration and the logarithmic duration

After fixing both marks and the later vertex, the spatial integral
of the squared heat kernel is 1/(4πr). The delay condition removes
exactly the part where the time gap r is shorter than the delay.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open Real
open NonlinearEW.Positive (marks marks_ae marks_rpow fromLog fromLog_pos fromLog_vertical
  sizes sizes_dilation sizes_integral logarithmic_size)
namespace EnergyChange
variable {d : ℝ}

lemma inverse_time (hs : 0 < s) (hd : 0 < d) :
    (∫⁻ t in Ioc 0 (s-d), ENNReal.ofReal (s-t)⁻¹) =
      ENNReal.ofReal (max 0 (log s - log d)) := by
  rcases le_total d s with ht|ht
  · have hp := sub_nonneg.mpr ht
    have hi : IntervalIntegrable (fun t : ℝ => (s-t)⁻¹) volume 0 (s-d) := by
      refine intervalIntegral.intervalIntegrable_inv (f:=fun t => s-t) ?_ (by fun_prop)
      rw [uIcc_of_le hp]
      intro t ht'
      have := ht'.2
      linarith
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 (s-d))] (fun t => (s-t)⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
      have := h.2
      exact inv_nonneg.mpr (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp hi) hn,
      ← intervalIntegral.integral_of_le hp,
      intervalIntegral.integral_comp_sub_left (fun t => t⁻¹) s,
      sub_sub_cancel,sub_zero,integral_inv_of_pos hd hs,Real.log_div hs.ne' hd.ne',
      max_eq_right (sub_nonneg.mpr (Real.log_le_log hd ht))]
  rw [Ioc_eq_empty (not_lt.mpr (sub_nonpos.mpr ht)),max_eq_left (sub_nonpos.mpr (Real.log_le_log hs ht))]
  simp

def slab (q : SpaceTime 2) (d : ℝ) (r : SpaceTime 2) : ℝ≥0∞ :=
  if 0 < r.1 ∧ r.1 < q.1 ∧ d ≤ q.1-r.1 then heat (q.1-r.1) q.2 r.2 ^ 2 else 0

@[fun_prop] lemma slab_meas {X : Type} [MeasurableSpace X]
    {q r : X → SpaceTime 2} {d : X → ℝ} (hq : Measurable q) (hd : Measurable d)
    (hr : Measurable r) : Measurable fun x => slab (q x) (d x) (r x) :=
  Measurable.ite ((measurableSet_lt (measurable_const (a:=(0:ℝ))) hr.fst).inter
    ((measurableSet_lt hr.fst hq.fst).inter (measurableSet_le hd (hq.fst.sub hr.fst))))
    ((Positive.measurable_heat_at (hq.fst.sub hr.fst) hq.snd hr.snd).pow_const 2) measurable_const

lemma slab_slice (q : SpaceTime 2) (hd : 0 < d) (t : ℝ) :
    (∫⁻ x, slab q d (t,x)) =
    (Ioc 0 (q.1-d)).indicator (fun r => Positive.heatUnit * ENNReal.ofReal (q.1-r)⁻¹) t := by
  by_cases he : t ∈ Ioc 0 (q.1-d)
  · have hl := he.2
    have ht : 0 < t ∧ t < q.1 ∧ d ≤ q.1-t := ⟨he.1,by linarith,by linarith⟩
    simp only [indicator_of_mem he,slab,ite_eq_left ht]
    exact Ordered.edgeMass_square (sub_pos.mpr ht.2.1) q.2
  have ht : ¬ (0 < t ∧ t < q.1 ∧ d ≤ q.1-t) := fun h => he ⟨h.1,by linarith [h.2.2]⟩
  simp only [indicator_of_notMem he,slab,ite_eq_right ht,lintegral_zero]

lemma slab_mass (q : SpaceTime 2) (hs : 0 < q.1) (hd : 0 < d) :
    (∫⁻ r, slab q d r) = ENNReal.ofReal ((4*π)⁻¹ * max 0 (log q.1 - log d)) := by
  change (∫⁻ r, slab q d r ∂volume.prod volume) = _
  have hm : Measurable (slab q d) := slab_meas measurable_const measurable_const measurable_id
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [slab_slice q hd]
  rw [lintegral_indicator measurableSet_Ioc,Positive.heatUnit,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,inverse_time hs hd,ENNReal.ofReal_mul
      (by positivity)]

def multiplier (k : Bool) (u v : ℝ) := if k then u+v else 1

lemma multiplier_nn (k : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ multiplier k u v := by
  cases k <;> simp [multiplier,add_nonneg hu hv]

@[fun_prop] lemma multiplier_meas {X : Type} [MeasurableSpace X] (k : Bool)
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => multiplier k (u x) (v x) := by
  cases k <;> simp [multiplier]
  exact hu.add hv

def body (α β : ℝ) (k : Bool) (q : SpaceTime 2) (u v : ℝ) (r : SpaceTime 2) :=
  ENNReal.ofReal (multiplier k u v * D.phi q ^ 2 * fluctScale α β ^ 2) *
    slab q (fluctScale α β * u * v / gap α) r

@[fun_prop] lemma body_meas {X : Type} [MeasurableSpace X] (α β : ℝ) (k : Bool)
    {q r : X → SpaceTime 2} {u v : X → ℝ}
    (hq : Measurable q) (hu : Measurable u) (hv : Measurable v) (hr : Measurable r) :
    Measurable fun x => body D α β k (q x) (u x) (v x) (r x) := by
  have hm := (phi_meas D).comp hq
  unfold body
  exact ((((multiplier_meas k hu hv).mul (hm.pow_const 2)).mul_const _).ennreal_ofReal).mul
    (slab_meas hq (by fun_prop) hr)

include hα h₂ hβ in
lemma kernel_eq (k : Bool) (b : ℝ) (z y : Z) :
    ENNReal.ofReal (multiplier k (mark α 0 b z.2.2) (mark α 0 b y.2.2) *
      (kept D α β 0 b (gap α) z y)^2) =
    ENNReal.ofReal (mark α 0 b z.2.2 ^ 2) * (ENNReal.ofReal (mark α 0 b y.2.2 ^ 2) *
      body D α β k (z.1,z.2.1) (mark α 0 b z.2.2) (mark α 0 b y.2.2) (y.1,y.2.1)) := by
  have hn := mark_nn hα h₂ (a:=0) le_rfl b
  have hk := multiplier_nn k (hn z.2.2) (hn y.2.2)
  have hδ : delay α β 0 b (gap α) z.2.2 y.2.2 =
      fluctScale α β * mark α 0 b z.2.2 * mark α 0 b y.2.2 / gap α := rfl
  by_cases hr : delay α β 0 b (gap α) z.2.2 y.2.2 ≤ z.1 - y.1
  · by_cases ht : 0 < y.1 ∧ y.1 < z.1
    · have he := And.intro ht.1 (And.intro ht.2 hr)
      simp only [kept,ite_eq_left hr,K,q,Stein.product,link,ite_eq_left ht,body,slab,← hδ,
        ite_eq_left he,ENNReal.toReal_mul,mark_weight hα h₂ hβ le_rfl]
      rw [← ENNReal.ofReal_toReal (heat_ne_top (z.1-y.1) z.2.1 y.2.1)]
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    simp [kept,hr,K,link,ht,body,slab,← hδ]
  simp [kept,hr,body,slab,← hδ]

end EnergyChange
end NonlinearEW.Sharp.Expansion
