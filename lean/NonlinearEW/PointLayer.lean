import NonlinearEW.PointAverage

/-! Integrating over a layer of jump sizes at one space-time location. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}

attribute [local irreducible] current before

def boost (α β a H : ℝ) :=
  (fluctScale α β)^2 * H * ∫ z, layer α a (fluctScale α β * H) z ∂levyMeasure α

def gain (N : Kernel Ω (Jump 2)) (α β a t : ℝ) (x : Space 2)
    (s : ℝ) (ω : Ω) (v : Space 2 × ℝ) :=
  Root.weight α t N (jump α β a t x) (ω,s,v)

variable {k : ℕ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
  (hH : 0 < H) (hR : 0 < R) (hs : s ∈ Ioo 0 t)
  (hb : invLevel k ≤ Stein.cutoff α / (fluctScale α β * H))

include hR in
omit [IsSFiniteKernel N] in
lemma gain_nn (N : Kernel Ω (Jump 2)) (α β a t : ℝ) (x : Space 2)
    (s : ℝ) (ω : Ω) (v : Space 2 × ℝ) :
    0 ≤ 2 * Root.cost R * gain N α β a t x s ω v :=
  mul_nonneg (mul_nonneg (by norm_num) (Root.cost_pos hR.le).le)
    (Root.weight_nn (α:=α) (t:=t) (N:=N) (j:=jump α β a t x) (ω,s,v))

include hH hb in
lemma boost_nn : 0 ≤ boost α β (invLevel k) H := by
  have hi : 0 ≤ ∫ z, layer α (invLevel k) (fluctScale α β * H) z ∂levyMeasure α := by
    apply integral_nonneg
    intro z
    rw [layer_eq (invLevel_pos k) hb]
    split <;> positivity
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hH.le) hi

include hα h₂ hβ hH hR hs hb in
omit [IsSFiniteKernel N] in
lemma atom_bound {ω : Ω} (hf : finitize (intensity 2 α) (N ω) = N ω)
    (hg : |before α (jump α β (invLevel k) t x) s (N ω)| ≤ R)
    (y : Space 2) (z : ℝ) :
    let u := density (t-s) x y * Profile.flat.step N α β (s,y) k ω
    (u - min u H) * ((fluctScale α β)^2 * H) *
      layer α (invLevel k) (fluctScale α β * H) z ≤
        2 * Root.cost R * gain N α β (invLevel k) t x s ω (y,z) := by
  let u := density (t-s) x y * Profile.flat.step N α β (s,y) k ω
  have hu : 0 ≤ u := mul_nonneg (density_nn _ _ _) ENNReal.toReal_nonneg
  have ha := invLevel_pos k
  have hA := fluctScale_pos hα h₂ hβ
  have hB := noiseScale_pos hα h₂
  have he : fluctScale α β * noiseScale α = β := by
    have he' : β / fluctScale α β = noiseScale α := normalized_coupling hα h₂ hβ
    rw [← he',mul_div_cancel₀ _ hA.ne']
  dsimp only
  rw [layer_eq ha hb]
  split
  swap
  · rw [mul_zero]; exact gain_nn hR _ _ _ _ _ _ _ _ _
  rename_i hz
  have hz' := ha.trans hz.1
  have hc : β*z*H ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hA hH)).mp hz.2
    change z*(fluctScale α β * H) ≤ (noiseScale α)⁻¹ at h
    rw [← one_div,le_div_iff₀ hB] at h
    rw [← he]
    convert h using 1
    ring
  have hj : jump α β (invLevel k) t x (s,y,z) (N ω) = (β*z)*u := by
    simp only [jump,fieldLink,link,ite_eq_left (show 0 < s ∧ s < t from hs),
      weightTop,indicator_of_mem (show z ∈ Ioi (invLevel k) from hz.1),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_pos hβ hz').le, pre,profileVersion,hf]
    rw [mul_assoc]
    rfl
  rw [gain,Root.weight,Smooth.gain_eq,
    ite_eq_left (show (s,y,z).1 ∈ Ioc 0 t from Ioo_subset_Ioc_self hs),hj]
  refine le_trans (le_of_eq ?_) (curvature_linear hg hH hu (mul_pos hβ hz').le hc)
  change (u-min u H)*(_*H)*(noiseScale α*z)^2 = _
  conv_rhs => rw [← he]
  ring

end Point
end NonlinearEW.Compensator
