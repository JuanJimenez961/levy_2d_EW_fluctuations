import NonlinearEW.SobolevMeasurable

/-!
# Test-function characterization of Sobolev representatives

Membership is expressed in terms of all Schwartz tests. This makes the
criterion stable under linear operations, independent of representatives
on null sets, and compatible with pointwise Fourier coordinates.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {s r : ℝ} {f g : E → ℂ}

/-- An integrable density with a specified Sobolev representative. -/
structure Represents (f : E → ℂ) (v : H^{s}(E)) : Prop where
  int : Integrable f
  eval : ∀ ψ : 𝓢(E,ℂ), test s ψ v = ∫ x, ψ x • f x

lemma represents_of_weighted (hf : Integrable f) (h : MemLp (weighted r f) 2 volume) :
    Represents f (represent hf h) := ⟨hf,represent_test hf h⟩

lemma integrable_pairing (hf : Integrable f) (ψ : 𝓢(E,ℂ)) :
    Integrable (fun x => ψ x • f x) :=
  hf.bdd_mul ψ.continuous.aestronglyMeasurable (ae_of_all _ (ψ.norm_le_seminorm ℂ))

namespace Represents

variable {u v : H^{s}(E)}

lemma congr (h : Represents f u) (he : f =ᵐ[volume] g) : Represents g u := by
  refine ⟨h.int.congr he,fun ψ => (h.eval ψ).trans (integral_congr_ae ?_)⟩
  filter_upwards [he] with x hx
  rw [hx]

lemma unique (h : Represents f u) (h' : Represents f v) : u = v := by
  apply BesselPotentialSpace.ext
  ext ψ
  exact (h.eval ψ).trans (h'.eval ψ).symm

lemma zero (s : ℝ) : Represents (fun _ : E => (0:ℂ)) (0 : H^{s}(E)) :=
  ⟨integrable_zero _ _ _,by simp⟩

lemma add (h : Represents f u) (h' : Represents g v) : Represents (f+g) (u+v) := by
  refine ⟨h.int.add h'.int,fun ψ => ?_⟩
  rw [map_add,h.eval,h'.eval,← integral_add (integrable_pairing h.int ψ)
    (integrable_pairing h'.int ψ)]
  simp only [Pi.add_apply,smul_add]

lemma sub (h : Represents f u) (h' : Represents g v) : Represents (f-g) (u-v) := by
  refine ⟨h.int.sub h'.int,fun ψ => ?_⟩
  rw [map_sub,h.eval,h'.eval,← integral_sub (integrable_pairing h.int ψ)
    (integrable_pairing h'.int ψ)]
  simp only [Pi.sub_apply,smul_sub]

lemma smul (h : Represents f u) (a : ℝ) : Represents (a • f) (a • u) := by
  refine ⟨h.int.smul a,fun ψ => ?_⟩
  rw [map_smul,h.eval,← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun x => smul_comm a (ψ x) (f x))

lemma spectrum_test {v : H^{-r}(E)} (h : Represents f v) (ψ : 𝓢(E,ℂ)) :
    (∫ z, ψ z • spectrum (-r) v z) = ∫ z, ψ z • weighted r f z := by
  rw [← Lp.toTemperedDistribution_apply,spectrum_eq,smulLeftCLM_apply_apply,
    TemperedDistribution.fourier_apply]
  have hg : HasTemperateGrowth (fun z : E => Complex.ofReal ((1 + ‖z‖^2) ^ (-r/2))) :=
    by fun_prop
  let φ := SchwartzMap.smulLeftCLM ℂ (fun z : E =>
    Complex.ofReal ((1 + ‖z‖^2) ^ (-r/2))) ψ
  change test (-r) (𝓕 φ) v = _
  rw [h.eval,integral_fft h.int]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [φ,SchwartzMap.smulLeftCLM_apply_apply hg,weighted,smul_eq_mul,Complex.real_smul]
  ring

lemma spectrum_ae {v : H^{-r}(E)} (h : Represents f v) :
    ⇑(spectrum (-r) v) =ᵐ[volume] weighted r f := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_weighted h.int r).locallyIntegrable
  intro g hg hc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have h₂ : ContDiff ℝ (⊤:ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using h.spectrum_test (h₁.toSchwartzMap h₂)

lemma weighted_L2 {v : H^{-r}(E)} (h : Represents f v) : MemLp (weighted r f) 2 volume :=
  (Lp.memLp (spectrum (-r) v)).ae_eq h.spectrum_ae

lemma norm_sq {v : H^{-r}(E)} (h : Represents f v) :
    ‖v‖^2 = ∫ z, ‖weighted r f z‖^2 := by
  rw [← (spectrum (-r)).norm_map v,norm_sq_L2]
  exact integral_congr_ae (h.spectrum_ae.mono fun z hz => congrArg (fun a : ℂ => ‖a‖^2) hz)

lemma measurable {A : Type*} [MeasurableSpace A] {X : A → H^{-r}(E)} {F : A → E → ℂ}
    (hm : Measurable (uncurry F)) (hX : ∀ a, Represents (F a) (X a)) :
    Measurable X :=
  measurable_of_spectrum (g := fun a => weighted r (F a)) (measurable_weighted hm _)
    (fun a => (hX a).spectrum_ae)

end Represents
end NonlinearEW.Sobolev
