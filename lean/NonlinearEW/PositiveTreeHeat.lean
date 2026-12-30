import NonlinearEW.PositiveTreeBound
import NonlinearEW.PositiveSelectedHeat
import NonlinearEW.PositiveMemoryless

/-!
# The one-step tilted heat and size integrals

Tilting by one half makes both logarithmic coordinates exponentially
integrable. The factors of `τ` cancel exactly.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Chain
open Real
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t : ℝ}

theorem half_marks : (∫⁻ z, ee (z/2) ∂marks) = 2 := by
  have h := marks_laplace (a := 2) (b := 1) (by norm_num) (by norm_num)
  simpa [ee,show (1:ℝ)-2 = -1 by norm_num] using h

theorem half_real : (∫⁻ z : ℝ in Ici 0, ee (-z/2)) = 2 := by
  have h := half_marks
  rw [marks,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at h
  refine Eq.trans ?_ h
  refine lintegral_congr fun z => ?_
  change ee (-z/2) = ee (-z) * ee (z/2)
  rw [← ee_add]
  congr 1; ring

def tiltedSize (τ β L z : ℝ) :=
  weight β 0 L z ^ 2 * ee (vertical τ (β*L) (β*z) / 2)

@[fun_prop] theorem tiltedSize_meas (τ β L : ℝ) : Measurable (tiltedSize τ β L) := by
  unfold tiltedSize vertical
  exact ((measurable_weight _ _ _).pow_const _).mul (by fun_prop)

theorem tiltedSize_mass (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hk : 0 ≤ κ)
    (he : α * β ^ α = κ * (2-α)^2) (hM : 0 < β*L) :
    (∫⁻ z, tiltedSize (2-α) β L z ∂levyMeasure α) =
      ENNReal.ofReal (κ * (2-α) * (β*L)^(2-α)) * 2 := by
  let F (v : ℝ) := ENNReal.ofReal v * ee (vertical (2-α) (β*L) v / 2)
  have hF : Measurable F := by unfold F vertical; fun_prop
  have h (z : ℝ) : tiltedSize (2-α) β L z = weight β 0 L z * F (β*z) := by
    by_cases hz : z ∈ Ioc 0 L <;> simp [tiltedSize,F,weight,hz,sq,mul_assoc]
  simp_rw [h]
  rw [sizes_dilation ha hβ L hF,he]
  unfold F
  rw [logarithmic_size ha' hk hM (F := fun z => ee (z/2)) (by fun_prop),half_marks]

def tiltedHeat (τ : ℝ) (x y : Plane) : ℝ → ℝ≥0∞ :=
  (Ioc 0 1).indicator (fun d => heat d x y ^ 2 * ee (-vertical τ 1 d / 2))

@[fun_prop] theorem measurable_tiltedHeat {D : Type*} [MeasurableSpace D] (τ : ℝ)
    {x y : D → Plane} {d : D → ℝ} (hx : Measurable x) (hy : Measurable y) (hd : Measurable d) :
    Measurable fun a => tiltedHeat τ (x a) (y a) (d a) := by
  have he : (fun a => tiltedHeat τ (x a) (y a) (d a)) =
      (d ⁻¹' Ioc 0 1).indicator
        (fun a => heat (d a) (x a) (y a) ^ 2 * ee (-vertical τ 1 (d a) / 2)) := by
    funext a; by_cases ha : d a ∈ Ioc 0 1 <;> simp [ha,tiltedHeat]
  rw [he]
  exact Measurable.indicator (by unfold vertical; fun_prop) (hd measurableSet_Ioc)

theorem tiltedHeat_mass (hτ : 0 < τ) (x : Plane) :
    (∫⁻ d : ℝ, ∫⁻ y, tiltedHeat τ x y d) = heatUnit * (ENNReal.ofReal τ⁻¹ * 2) := by
  rw [← half_real,← logarithmic_gap hτ zero_lt_one (F := fun z => ee (-z/2)),
    ← lintegral_const_mul' _ _ (show heatUnit ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun d => ?_
  by_cases hd : d ∈ Ioc 0 (1:ℝ)
  · have hd' := hd.1
    have he : height τ d 1 = vertical τ 1 d := by
      rw [height,vertical,max_eq_right (Real.log_nonneg ((one_le_div hd').mpr hd.2))]
    simp only [indicator_of_mem hd,tiltedHeat,he,heat_square hd']
    rw [lintegral_mul_const _ (by fun_prop),lintegral_const_mul _ (by fun_prop),
      halfHeat_transition.lintegral_eq_one _ _ hd',mul_one,mul_assoc]
  · simp [tiltedHeat,hd]

theorem tiltedHeat_symm (τ : ℝ) (x y : Plane) (d : ℝ) :
    tiltedHeat τ x y d = tiltedHeat τ y x d := by
  unfold tiltedHeat
  simp_rw [fun t => planar_symm t x y]


def tiltedVertex (τ β L : ℝ) (z : Atom Plane) := tiltedSize τ β L z.2.2

def tiltedEdge (τ : ℝ) (z q : Atom Plane) :=
  tiltedHeat τ z.2.1 q.2.1 (z.1 - q.1)

theorem tilted_mass (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hk : 0 ≤ κ)
    (he : α * β ^ α = κ * (2-α)^2) (hM : 0 < β*L)
    {D : ℝ → ℝ} (hd : Measurable D)
    (hD : ∀ F : ℝ → ℝ≥0∞, (∫⁻ s, F (D s)) = ∫⁻ s, F s) (x : Plane) :
    (∫⁻ z, tiltedVertex (2-α) β L z * tiltedHeat (2-α) x z.2.1 (D z.1)
      ∂intensity 2 α) = 4 * ENNReal.ofReal (zParam κ (β*L) (2-α)) := by
  have hτ := sub_pos.mpr ha'
  have hm : Measurable fun z : Atom Plane =>
      tiltedVertex (2-α) β L z * tiltedHeat (2-α) x z.2.1 (D z.1) :=
    ((tiltedSize_meas _ _ _).comp measurable_snd.snd).mul (by fun_prop)
  rw [show intensity 2 α = volume.prod (volume.prod (levyMeasure α)) from rfl,
    lintegral_prod _ hm.aemeasurable]
  have hm' (s : ℝ) : Measurable (fun z : Plane × ℝ =>
      tiltedVertex (2-α) β L (s,z) * tiltedHeat (2-α) x z.1 (D s)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  refine Eq.trans (b := ∫⁻ s : ℝ, ∫⁻ y : Plane, ∫⁻ z,
    tiltedSize (2-α) β L z * tiltedHeat (2-α) x y (D s) ∂levyMeasure α)
    (lintegral_congr fun s => lintegral_prod _ (hm' s).aemeasurable) ?_
  have hz (x y : Plane) (t : ℝ) :
      (∫⁻ z, tiltedSize (2-α) β L z * tiltedHeat (2-α) x y t ∂levyMeasure α) =
        ENNReal.ofReal (κ * (2-α) * (β*L)^(2-α)) * 2 * tiltedHeat (2-α) x y t := by
    rw [lintegral_mul_const _ (tiltedSize_meas _ _ _),tiltedSize_mass ha ha' hβ hk he hM]
  have hv (s : ℝ) : Measurable fun y => tiltedHeat (2-α) x y (D s) := by fun_prop
  simp only [hz,lintegral_const_mul _ (hv _)]
  have hD' : Measurable fun s => ∫⁻ y, tiltedHeat (2-α) x y (D s) := by fun_prop
  rw [lintegral_const_mul _ hD',hD (fun d => ∫⁻ y, tiltedHeat (2-α) x y d),
    tiltedHeat_mass hτ,← physical_constant hτ hk hM]
  ring

theorem heat_edges (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hk : 0 ≤ κ)
    (he : α * β ^ α = κ * (2-α)^2) (hM : 0 < β*L) :
    EdgeBound (intensity 2 α) (tiltedVertex (2-α) β L) (tiltedEdge (2-α))
      (4 * ENNReal.ofReal (zParam κ (β*L) (2-α))) := by
  refine ⟨(tiltedSize_meas _ _ _).comp measurable_snd.snd,
    by unfold uncurry tiltedEdge; fun_prop,?_,?_⟩
  · intro z
    exact (tilted_mass ha ha' hβ hk he hM (D := fun s => z.1-s) (by fun_prop)
      (fun f => lintegral_sub_left_eq_self f z.1) z.2.1).le
  · intro z
    unfold tiltedEdge
    simp_rw [fun x t => tiltedHeat_symm (2-α) x z.2.1 t]
    exact (tilted_mass ha ha' hβ hk he hM (D := fun s => s-z.1) (by fun_prop)
      (fun f => lintegral_sub_right_eq_self f z.1) z.2.1).le

end Chain
end NonlinearEW.Positive
