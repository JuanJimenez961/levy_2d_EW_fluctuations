import NonlinearEW.CoupledCost
import NonlinearEW.CoupledWhite

/-! The limiting covariance and deterministic errors in a projected joint normal approximation. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.CoupledLaw
open NonlinearEW.Positive NonlinearEW.Positive.Normal

variable {ι : Type*} [Fintype ι] {d : ι → Flat.Probe} {c : ι → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N] {X Y R S : Ω → ℝ}
  {t G H U V T H' U' V' α β κ E D L K κ₀ A q ρ : ℝ} {x : Mesh q A D E}
  {B F : ℝ × Plane → ℝ}

lemma response_assembly (d : ι → Flat.Probe) (c : ι → ℝ) :
    assembly (fun i => (d i).phi) c = (Coupled.response d c).val := by
  funext p
  simp only [Coupled.response,Joint.combined,Joint.combo,assembly,Flat.Probe.kernel]

def energyRow (d : ι → Flat.Probe) (c : ι → ℝ) (Z : Test 2) (κ w : ℝ) :=
  variance κ * (combinedEnergy d c : ℝ) +
    w * ((∫ q, ((Coupled.response d c).val q + Z.val q)^2) - (combinedEnergy d c : ℝ))

lemma energy_limit {k w : ℕ → ℝ} {g : ℝ} (hg : g ∈ Ioo 0 critical)
    (hk : Tendsto k atTop (𝓝 g)) (hw : Tendsto w atTop (𝓝 1))
    (d : ι → Flat.Probe) (c : ι → ℝ) (Z : Test 2) (hF : Transport.future Z) :
    Tendsto (fun n => energyRow d c Z (k n) (w n)) atTop
      (𝓝 ((Coupled.energy g Z d c).toNNReal:ℝ)) := by
  rw [Real.coe_toNNReal _ (Coupled.energy_nonneg ⟨hg.1.le,hg.2⟩ hF d c)]
  have hx := ((variance_continuous hg).tendsto.comp hk).mul_const (combinedEnergy d c : ℝ)
  have hy := hw.mul_const ((∫ q, ((Coupled.response d c).val q + Z.val q)^2) -
    (combinedEnergy d c : ℝ))
  have he : Coupled.energy g Z d c = energyRow d c Z g 1 := by
    unfold Coupled.energy energyRow
    ring
  rw [he]
  exact hx.add hy

lemma energy_form (d : ι → Flat.Probe) (c : ι → ℝ) {Z : Test 2}
    (hF : Endpoint T Z.val H V) (ht : ∀ i, (d i).t ≤ T) (w : ℝ) :
    variance κ * area (assembly (fun i => (d i).phi) c) 0 T +
      w * (area (fun p => assembly (fun i => (d i).phi) c p + Z.val p) 0 T -
        area (assembly (fun i => (d i).phi) c) 0 T) =
    energyRow d c Z κ w := by
  rw [(sum_endpoint (Endpoint.combine (fun i => probe_endpoint (d i) (ht i)) c) hF).area,
    combined_energy d c ht,response_assembly]
  rfl

def mixedLoss (x : Mesh q A D E) (G ρ M T K κ₀ : ℝ) (d : ι → Flat.Probe)
    (c : ι → ℝ) (H V τ : ℝ) :=
  outputLoss x G ρ M T K κ₀ d c τ +
    (normalConstant * (2 * (costFactor G ρ T (amplitude d c) (sliceCap d c) κ₀ +
        costFactor G ρ T H (H*V) κ₀)) * τ^E +
      x.dev G ρ M T K (sliceCap d c) * Real.sqrt (smallScale τ) * Stein.m 1)

lemma mixedLoss_limit (s : Schedule G T 0 1) (κ₀ H V : ℝ) (d : ι → Flat.Probe) (c : ι → ℝ) :
    Tendsto (mixedLoss s.mesh G s.slack (minimumCap T G) T s.K κ₀ d c H V)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := smallScale_tendsto
  have hs := hm.sqrt
  rw [Real.sqrt_zero] at hs
  unfold mixedLoss outputLoss
  simp only [Real.rpow_one]
  convert (((hm.const_mul (combinedBound (fun i => probeCost G s.slack T 0 κ₀ (d i)) c)).add
    (hs.const_mul (s.mesh.dev G s.slack (minimumCap T G) T s.K (sliceCap d c)))).add
    ((h.const_mul (normalConstant * (2 * (costFactor G s.slack T (amplitude d c)
      (sliceCap d c) κ₀ + costFactor G s.slack T H (H*V) κ₀)))).add
      ((hs.const_mul (s.mesh.dev G s.slack (minimumCap T G) T s.K (sliceCap d c))).mul_const
        (Stein.m 1)))) using 2
  simp

end NonlinearEW.CoupledLaw
