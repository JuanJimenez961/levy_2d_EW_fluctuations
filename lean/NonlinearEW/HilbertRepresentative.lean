import NonlinearEW.HilbertGaussian

/-!
# Deterministic kernels on the half-space and independence of representatives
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

variable {f : SpaceTime d → H} {G : Input d H}

lemma times_meas (d : ℕ) : MeasurableSet (Transport.times d) :=
  measurableSet_Ioi.prod .univ

omit [CompleteSpace H] [InnerProductSpace ℝ H] [SecondCountableTopology H] in
/-- Extend a merely almost-everywhere defined L¹ ∩ L² kernel by zero.
No pointwise boundedness or regularity is required. -/
theorem exists_input (hi : IntegrableOn f (Transport.times d))
    (hs : MemLp f 2 (volume.restrict (Transport.times d))) :
    ∃ F : Input d H, F.Future ∧ F.val =ᵐ[volume.restrict (Transport.times d)] f := by
  let g := hi.aemeasurable.mk f
  have hm : Measurable g := hi.aemeasurable.measurable_mk
  have he : f =ᵐ[volume.restrict (Transport.times d)] g := hi.aemeasurable.ae_eq_mk
  have hg : MemLp ((Transport.times d).indicator g) 2 volume :=
    (memLp_indicator_iff_restrict (times_meas d).nullMeasurableSet).mpr (hs.ae_eq he)
  refine ⟨⟨_,hm.indicator (times_meas d),(integrable_indicator_iff (times_meas d)).mpr
      (hi.integrable.congr he),(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg⟩,
    fun q hq => indicator_of_notMem (show q ∉ Transport.times d from fun h => (not_lt.mpr hq) h.1) g,?_⟩
  filter_upwards [ae_restrict_mem (times_meas d),he] with q hq h
  exact (indicator_of_mem hq _).trans h.symm

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma IsWhiteIntegral.congr_input (hY : IsWhiteIntegral F W Y)
    (he : F.val =ᵐ[volume.restrict (Transport.times d)] G.val) : IsWhiteIntegral G W Y := by
  refine ⟨hY.meas,fun L => ?_⟩
  have hl : Transport.l2 (F.project L) = Transport.l2 (G.project L) := by
    apply MemLp.toLp_congr
    filter_upwards [(Transport.preserving d).symm.quasiMeasurePreserving.ae he] with z hz
    exact congrArg L hz
  have hw := hY.project L
  unfold Transport.white at *
  rwa [hl] at hw

omit [CompleteSpace H] [SecondCountableTopology H] [InnerProductSpace ℝ H] [BorelSpace H] in
lemma Input.ae_eq (hF : F.Future) (hG : G.Future)
    (he : F.val =ᵐ[volume.restrict (Transport.times d)] G.val) : F.val =ᵐ[volume] G.val := by
  filter_upwards [(ae_restrict_iff' (times_meas d)).mp he] with z hz
  rcases le_or_gt z.1 0 with h|h
  · rw [hF z h,hG z h]
  · exact hz ⟨h,mem_univ _⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {α : ℝ} {X : Ω → H}

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
lemma sample_eq {f g : Atom (Fin d → ℝ) → H} (hN : SatisfiesMecke N P (intensity d α))
    (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[intensity d α] g) :
    ∀ᵐ ω ∂P, f =ᵐ[N ω] g := by
  have hm := (hf.sub hg).eNorm
  have hz : (∫⁻ ω, ∫⁻ z, ‖(f - g) z‖ₑ ∂N ω ∂P) = 0 := by
    rw [campbell hN (hf.sub hg)]
    exact (lintegral_eq_zero_iff hm).mpr (he.mono fun _ h => by simp [h])
  filter_upwards [(lintegral_eq_zero_iff (hm.lintegral_kernel (κ:=N))).mp hz] with ω hω
  filter_upwards [(lintegral_eq_zero_iff hm).mp hω] with z hz
  simpa [sub_eq_zero] using hz

omit [CompleteSpace H] in
lemma Input.cut_congr (hN : SatisfiesMecke N P (intensity d α)) (he : F.val =ᵐ[volume] G.val)
    (l : ℝ) : F.cut α N l =ᵐ[P] G.cut α N l := by
  have ht := (measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (Fin d → ℝ)) (levyMeasure α)).symm.quasiMeasurePreserving
  have hm : F.marked α (Ioi l) =ᵐ[intensity d α] G.marked α (Ioi l) := by
    filter_upwards [ht.ae (Measure.quasiMeasurePreserving_fst.ae he)] with z hz
    exact congrArg (fun x : H => (noiseScale α * (Ioi l).indicator id z.2.2) • x) hz
  filter_upwards [sample_eq hN (F.marked_meas α measurableSet_Ioi)
    (G.marked_meas α measurableSet_Ioi) hm] with ω hω
  exact congrArg₂ (· - ·) (integral_congr_ae hω) (integral_congr_ae hm)

omit [CompleteSpace H] in
lemma IsIntegral.congr_input (hX : IsIntegral F α N P X)
    (hN : SatisfiesMecke N P (intensity d α)) (hF : F.Future) (hG : G.Future)
    (he : F.val =ᵐ[volume.restrict (Transport.times d)] G.val) : IsIntegral G α N P X := by
  refine ⟨hX.meas,hX.int,hX.approx.congr fun l => integral_congr_ae ?_⟩
  filter_upwards [Input.cut_congr hN (Input.ae_eq hF hG he) l] with ω hω
  rw [hω]

end

end NonlinearEW.Hilbert
