import NonlinearEW.SobolevEW

/-!
# A common product for the driving noise, fields and bounded probes

Use a disjoint index for each space-time noise window, each observation
time and spatial window, and each separately tested Borel observation.
The closed compatibility constraints affect only the windows.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Combined
open NonlinearEW.White NonlinearEW.Hilbert NonlinearEW.Sobolev.Planar

variable {ι κ : Type*} {q r : ℝ}
  {T : ι → ℝ} {D : κ → Flat.Probe}

structure Fiber where
  carrier : Type
  [norm : NormedAddCommGroup carrier]
  [ip : InnerProductSpace ℝ carrier]
  [complete : CompleteSpace carrier]
  [meas : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  [countable : SecondCountableTopology carrier]

attribute [instance] Fiber.norm Fiber.ip Fiber.complete Fiber.meas Fiber.borel Fiber.countable

def Fiber.of (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] : Fiber := ⟨E⟩

abbrev Index (ι κ : Type*) := ℕ ⊕ (ι × ℕ) ⊕ κ

def fiber (q r : ℝ) : Index ι κ → Fiber
  | .inl _ => Fiber.of H^{-q}(Space3)
  | .inr (.inl _) => Fiber.of H^{-r}(Space2)
  | .inr (.inr _) => Fiber.of ℝ

abbrev Ambient (ι κ : Type*) (q r : ℝ) := (i : Index ι κ) → (fiber q r i).carrier
abbrev State (ι κ : Type*) (q r : ℝ) :=
  Local Space3 (-q) × (ι → Local Space2 (-r)) × (κ → ℝ)

def noise (v : Ambient ι κ q r) (j : ℕ) : H^{-q}(Space3) := v (.inl j)
def field (v : Ambient ι κ q r) (i : ι) (j : ℕ) : H^{-r}(Space2) := v (.inr (.inl (i,j)))
def probe (v : Ambient ι κ q r) (k : κ) : ℝ := v (.inr (.inr k))

def compatible (ι κ : Type*) (q r : ℝ) : Set (Ambient ι κ q r) :=
  {v | noise v ∈ localSet Space3 (-q) ∧ ∀ i, field v i ∈ localSet Space2 (-r)}

lemma continuous_noise : Continuous (noise (ι:=ι) (κ:=κ) (q:=q) (r:=r)) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_field (i : ι) : Continuous (fun v : Ambient ι κ q r => field v i) :=
  continuous_pi fun _ => continuous_apply _

lemma closed_compatible : IsClosed (compatible ι κ q r) := by
  have he : compatible ι κ q r = (noise ⁻¹' localSet Space3 (-q)) ∩
      ⋂ i, (fun v => field v i) ⁻¹' localSet Space2 (-r) := by
    ext v
    simp [compatible]
  rw [he]
  exact ((localSet_closed _).preimage continuous_noise).inter
    (isClosed_iInter fun i => (localSet_closed _).preimage (continuous_field i))

def unpack (v : State ι κ q r) : Ambient ι κ q r
  | .inl j => v.1.val j
  | .inr (.inl (i,j)) => (v.2.1 i).val j
  | .inr (.inr k) => v.2.2 k

lemma continuous_unpack : Continuous (unpack (ι:=ι) (κ:=κ) (q:=q) (r:=r)) := by
  apply continuous_pi
  rintro (j|⟨i,j⟩|k)
  · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_apply j).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  · exact (continuous_apply k).comp (continuous_snd.comp continuous_snd)

lemma compatible_nonempty : (compatible ι κ q r).Nonempty := by
  obtain ⟨v,hv⟩ := localSet_nonempty (E:=Space3) (-q)
  obtain ⟨w,hw⟩ := localSet_nonempty (E:=Space2) (-r)
  exact ⟨unpack (ι:=ι) (κ:=κ) (⟨v,hv⟩,(fun _ => ⟨w,hw⟩),0),hv,fun _ => hw⟩

def pack (v : compatible ι κ q r) : State ι κ q r :=
  (⟨noise v.val,v.property.1⟩,(fun i => ⟨field v.val i,v.property.2 i⟩),probe v.val)

lemma continuous_pack : Continuous (pack (ι:=ι) (κ:=κ) (q:=q) (r:=r)) := by
  refine Continuous.prodMk ((continuous_noise.comp continuous_subtype_val).subtype_mk _) ?_
  refine Continuous.prodMk (continuous_pi fun i =>
    ((continuous_field i).comp continuous_subtype_val).subtype_mk _) ?_
  exact continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val

lemma unpack_pack (v : compatible ι κ q r) : unpack (pack v) = v.val := by
  funext i
  rcases i with j|⟨i,j⟩|k <;> rfl

def scalar (B : Test 2) : Input 2 ℝ where
  val := B.val
  meas := B.meas
  int := B.int
  sq := by simpa only [Real.norm_eq_abs,sq_abs] using B.sq

def kernels (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    (j : Index ι κ) → Input 2 (fiber q r j).carrier
  | .inl j => noiseInput hq (window Space3 j)
  | .inr (.inl (i,j)) => heatInput hr (window Space2 j) (ht i)
  | .inr (.inr k) => scalar (D k).data.o.asTest

def LimitLaw (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (ν : Measure (State ι κ q r)) :=
  FamilyLaw (kernels hq hr ht D) (ν.map unpack)

end Combined
end NonlinearEW.Sobolev
