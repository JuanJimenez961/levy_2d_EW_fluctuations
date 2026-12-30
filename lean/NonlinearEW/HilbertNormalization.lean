import NonlinearEW.HilbertHalfSpace
import NonlinearEW.Scales
import PoissonRM.Transport
import StablePAM.Comparison.ComparisonMarks

/-!
# The two mark conventions for the compensated Hilbert integral
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  {ξ : LevyIntegration.Noise d P'} {W : ξ.Isonormal}
  {F : Input d H} {Y Z : Ω' → H}
variable {α β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {P : Measure Ω} {X : Ω → H}

def rescale (d : ℕ) (hβ : 0 < β) : Atom (Fin d → ℝ) ≃ᵐ Atom (Fin d → ℝ) :=
  (MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl (Fin d → ℝ)).prodCongr (MeasurableEquiv.mulLeft₀ β hβ.ne'))

def rescaledIntensity (d : ℕ) (α β : ℝ) : Measure (Atom (Fin d → ℝ)) :=
  volume.prod (volume.prod (ENNReal.ofReal (β^α) • levyMeasure α))

lemma rescale_intensity (d : ℕ) (ha : 1 < α) (hβ : 0 < β) :
    (intensity d α).map (rescale d hβ) = rescaledIntensity d α β := by
  have hm : Measurable (fun z : ℝ => β*z) := by fun_prop
  change ((volume : Measure ℝ).prod ((volume : Measure (Fin d → ℝ)).prod (levyMeasure α))).map
    (Prod.map id (Prod.map id (fun z : ℝ => β*z))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm,Measure.map_id,Measure.map_id,
    map_mul_levyMeasure (by linarith) hβ]
  rfl

lemma rescale_mecke (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hβ : 0 < β) :
    SatisfiesMecke (N.map (rescale d hβ)) P (rescaledIntensity d α β) := by
  rw [←rescale_intensity d ha hβ]
  exact satisfiesMecke_map hN _

def Input.rawMark (F : Input d H) (l : ℝ) (z : Atom (Fin d → ℝ)) :=
  (Ioi l).indicator id z.2.2 • F.val (z.1,z.2.1)

def Input.rawCut (F : Input d H) (μ : Measure (Atom (Fin d → ℝ)))
    (N : Kernel Ω (Atom (Fin d → ℝ))) (l : ℝ) (ω : Ω) :=
  centered (F.rawMark l) μ (N ω)

structure IsRawIntegral (F : Input d H) (μ : Measure (Atom (Fin d → ℝ)))
    (N : Kernel Ω (Atom (Fin d → ℝ))) (P : Measure Ω) (X : Ω → H) : Prop where
  meas : Measurable X
  int : Integrable X P
  approx : Tendsto (fun l => ∫ ω, ‖F.rawCut μ N l ω - X ω‖ ∂P) (𝓝[>] 0) (𝓝 0)

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma Input.raw_eq (F : Input d H) (α : ℝ) (N : Kernel Ω (Atom (Fin d → ℝ)))
    (l : ℝ) (ω : Ω) :
    F.cut α N l ω = noiseScale α • F.rawCut (intensity d α) N l ω := by
  have hm (z) : F.marked α (Ioi l) z = noiseScale α • F.rawMark l z := by
    rw [Input.marked,Input.rawMark,mul_smul]
  simp only [Input.cut,Input.rawCut,centered,hm,integral_smul,smul_sub]

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma Input.raw_rescale (F : Input d H) (ha : 1 < α) (hβ : 0 < β)
    (N : Kernel Ω (Atom (Fin d → ℝ))) (l : ℝ) (ω : Ω) :
    F.rawCut (rescaledIntensity d α β) (N.map (rescale d hβ)) l ω =
      β • F.rawCut (intensity d α) N (l/β) ω := by
  have he (z) : F.rawMark l (rescale d hβ z) = β • F.rawMark (l/β) z := by
    change (Ioi l).indicator id (β*z.2.2) • F.val (z.1,z.2.1) = _
    rw [Input.rawMark,←mul_smul]
    by_cases h : l/β < z.2.2
    · have hh : β*z.2.2 ∈ Ioi l := by rw [mem_Ioi,mul_comm]; exact (div_lt_iff₀ hβ).mp h
      rw [indicator_of_mem hh,indicator_of_mem (show z.2.2 ∈ Ioi (l/β) from h)]
      rfl
    · have hh : β*z.2.2 ∉ Ioi l := by rw [mem_Ioi,mul_comm,←div_lt_iff₀ hβ]; exact h
      rw [indicator_of_notMem hh,indicator_of_notMem (show z.2.2 ∉ Ioi (l/β) from h),mul_zero]
  rw [Input.rawCut,Input.rawCut,centered,centered,Kernel.map_apply _ (rescale d hβ).measurable,
    ←rescale_intensity d ha hβ,(rescale d hβ).measurableEmbedding.integral_map,
    (rescale d hβ).measurableEmbedding.integral_map]
  simp only [he,integral_smul,smul_sub]

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma Input.scaled_eq (F : Input d H) (ha : 1 < α) (hb : α < 2) (hβ : 0 < β)
    (N : Kernel Ω (Atom (Fin d → ℝ))) (l : ℝ) (ω : Ω) :
    (scale α (α * β^α))⁻¹ • F.rawCut (rescaledIntensity d α β)
      (N.map (rescale d hβ)) l ω = F.cut α N (l/β) ω := by
  rw [F.raw_rescale ha hβ,F.raw_eq,←normalized_coupling ha hb hβ,←mul_smul,
    div_eq_inv_mul β (scale α (α * β^α))]

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma IsIntegral.raw (hX : IsIntegral F α N P X) (ha : 1 < α) (hb : α < 2) :
    IsRawIntegral F (intensity d α) N P (fun ω => (noiseScale α)⁻¹ • X ω) := by
  refine ⟨hX.meas.const_smul _,hX.int.smul _,?_⟩
  have ht := hX.approx.const_mul ‖(noiseScale α)⁻¹‖
  rw [mul_zero] at ht
  apply ht.congr
  intro l
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [←norm_smul,smul_sub,F.raw_eq,inv_smul_smul₀ (noiseScale_pos ha hb).ne']

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma IsRawIntegral.mapped (hX : IsRawIntegral F (intensity d α) N P X)
    (ha : 1 < α) (hβ : 0 < β) :
    IsRawIntegral F (rescaledIntensity d α β) (N.map (rescale d hβ)) P
      (fun ω => β • X ω) := by
  refine ⟨hX.meas.const_smul _,hX.int.smul _,?_⟩
  have hd : Tendsto (fun l => l/β) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [id_eq,zero_div] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s:=Ioi 0))).div_const β)
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact div_pos hl hβ
  have ht := (hX.approx.comp hd).const_mul ‖β‖
  rw [mul_zero] at ht
  apply ht.congr
  intro l
  simp only [comp_apply,F.raw_rescale ha hβ,←smul_sub,norm_smul,integral_const_mul]

omit [CompleteSpace H] [SecondCountableTopology H] in
/-- On the original sample space the normalized integral is exactly
both the stable integral multiplied by r and the compensated integral
in the v marks divided by a. The latter random measure has intensity
obtained by multiplying the Lévy measure by β^α. -/
theorem IsIntegral.normalization (hX : IsIntegral F α N P X)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hb : α < 2) (hβ : 0 < β) :
    SatisfiesMecke (N.map (rescale d hβ)) P (rescaledIntensity d α β) ∧
    ∃ Z V : Ω → H, IsRawIntegral F (intensity d α) N P Z ∧
      IsRawIntegral F (rescaledIntensity d α β) (N.map (rescale d hβ)) P V ∧
      ∀ ω, X ω = noiseScale α • Z ω ∧ X ω = (scale α (α * β^α))⁻¹ • V ω := by
  have hz := hX.raw ha hb
  refine ⟨rescale_mecke hN ha hβ,_,_,hz,hz.mapped ha hβ,fun ω => ?_⟩
  rw [←mul_smul (scale α (α * β^α))⁻¹ β,←div_eq_inv_mul,normalized_coupling ha hb hβ,
    smul_inv_smul₀ (noiseScale_pos ha hb).ne']
  exact ⟨rfl,rfl⟩

end NonlinearEW.Hilbert
