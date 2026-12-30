import NonlinearEW.IsoSource
import NonlinearEW.SignedIntegral

/-! The isometry from square-summable coefficients and the law of the Gaussian series. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

variable {ι : Type*}

lemma linear_coord (c : ι → ℝ) (s : Finset ι) :
    ⇑(∑ i ∈ s, c i • coord i) =ᵐ[law ι]
      fun ω => ∑ i : s, c i * normal (i:ι) ω := by
  rw [Finset.sum_subtype s (fun x => Iff.rfl) (fun i => c i • coord i)]
  have ha (i : s) : ⇑(c i • coord (i:ι)) =ᵐ[law ι] fun ω => c i * normal (i:ι) ω :=
    (Lp.coeFn_smul (c i) (coord (i:ι))).trans ((coord_ae (i:ι)).mono fun _ h => by simp [h])
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : s => c i • coord (i:ι)),
    ae_all_iff.mpr ha] with ω hw hw'
  rw [hw, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hw' i)

lemma linear_gauss (c : ι → ℝ) (s : Finset ι) :
    HasGaussianLaw (⇑(∑ i ∈ s, c i • coord i)) (law ι) := by
  apply HasGaussianLaw.congr _ (linear_coord c s).symm
  let X (i : s) := (fun x : ℝ => c i * x) ∘ normal (i:ι)
  have h : iIndepFun X (law ι) :=
    (independent.precomp (g:=fun i : s => (i:ι)) Subtype.val_injective).comp
      (fun i x => c i * x) (fun i => by fun_prop)
  exact h.hasGaussianLaw_fun_sum (fun i => (normal_law (i:ι)).hasGaussianLaw.smul (c i))

lemma linear_mean (c : ι → ℝ) (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, c i • coord i) ω ∂law ι) = 0 := by
  rw [integral_congr_ae (linear_coord c s),integral_finsetSum]
  · simp [integral_const_mul, normal_mean]
  · exact fun i _ => ((normal_mem (i:ι)).integrable (by norm_num)).const_mul (c i)

lemma linear_law (c : ι → ℝ) (s : Finset ι) :
    (law ι).map (⇑(∑ i ∈ s, c i • coord i)) =
      gaussianReal 0 (Real.toNNReal (‖∑ i ∈ s, c i • coord i‖ ^ 2)) := by
  rw [(linear_gauss c s).map_eq_gaussianReal,
    variance_eq_integral (Lp.stronglyMeasurable _).aemeasurable, linear_mean,
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sub_zero,sq]

def series (ι : Type*) : lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (law ι) :=
  orthogonal.orthogonalFamily.linearIsometry

lemma series_sum (x : lp (fun _ : ι => ℝ) 2) :
    HasSum (fun i => x i • coord i) (series ι x) := by
  exact (orthogonal.orthogonalFamily.summable_of_lp x).hasSum

lemma gaussian_char_continuous (t : ℝ) :
    Continuous (fun u : ℝ => charFun (gaussianReal 0 (Real.toNNReal (u^2))) t) := by
  simp only [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  exact Complex.continuous_exp.comp (continuous_const.sub
    (((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul continuous_const).div_const 2))

lemma series_law (x : lp (fun _ : ι => ℝ) 2) :
    (law ι).map (series ι x) = gaussianReal 0 (Real.toNNReal (‖x‖ ^ 2)) := by
  have hh : series ι x ∈ closure (range (fun s : Finset ι => ∑ i ∈ s, x i • coord i)) :=
    mem_closure_of_tendsto (series_sum x) (Eventually.of_forall fun s => ⟨s,rfl⟩)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hh
  have he (n : ℕ) : (law ι).map (u n) = gaussianReal 0 (Real.toNNReal (‖u n‖ ^ 2)) := by
    obtain ⟨s,hs⟩ := hu n
    rw [← hs]
    exact linear_law (fun i => x i) s
  have hc := (tendstoInMeasure_of_tendsto_Lp ht).tendstoInDistribution
    (fun i => (Lp.stronglyMeasurable _).aemeasurable)
  apply Measure.ext_of_charFun
  ext1 t
  refine tendsto_nhds_unique (hc.tendsto_charFun t) ?_
  simp only [he]
  have h := ht.norm
  rw [LinearIsometry.norm_map] at h
  exact ((gaussian_char_continuous t).tendsto _).comp h

end NonlinearEW.Canonical
