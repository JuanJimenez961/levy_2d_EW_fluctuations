import NonlinearEW.ThinCompare

/-! Monotonicity in the coupling of the bounded observable x ↦ min(x,1).
All equations below use the same normalization of stable white noise. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Thinning
open NonlinearEW.White
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a c : ℝ}

variable {q : SpaceTime 2}

def score (P : Measure Ω) (N : Kernel Ω Profile.Z) [IsSFiniteKernel N]
    (α β : ℝ) (q : SpaceTime 2) :=
  ∫ ω, min (Profile.flat.full N α β q ω) 1 ∂P

lemma score_nn (P : Measure Ω) (N : Kernel Ω Profile.Z) [IsSFiniteKernel N]
    (α β : ℝ) (q : SpaceTime 2) : 0 ≤ score P N α β q :=
  integral_nonneg fun _ => le_min (Profile.flat.full_nonneg _ _) zero_le_one

lemma score_limit (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 ≤ β) (hq : 0 < q.1) :
    Tendsto (fun a => ∫ ω, truncated N α β a q ω ∂P) (𝓝[>] 0)
      (𝓝 (score P N α β q)) := by
  have h0 := Profile.flat.top_uniform hN hα hβ h₂ q.1
  have hg : Integrable (fun ω => min (Profile.flat.full N α β q ω) 1) P := by
    refine (integrable_const (1:ℝ)).mono'
      ((Profile.flat.full_at q).min measurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Profile.flat.full_nonneg _ _) zero_le_one)]
    exact min_le_right _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h' : Tendsto (fun a => eLpNorm
      (Profile.flat.topAt N α β a q - Profile.flat.full N α β q) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) ?_
    intro a
    exact le_iSup (fun r : {p : SpaceTime 2 // p.1 ∈ Ioc 0 q.1} =>
      eLpNorm ((Profile.flat.topAt N α β a - Profile.flat.full N α β) r.val) 1 P)
        ⟨q,hq,le_rfl⟩
  have hl := (ENNReal.tendsto_toReal (a:=0) ENNReal.zero_ne_top).comp h'
  rw [ENNReal.toReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hf : Integrable (Profile.flat.topAt N α β a q) P := by
    refine integrable_toReal_of_lintegral_ne_top (Profile.flat.top_at q).aemeasurable ?_
    rw [top_mean _ hN hα hβ (show 0 < a from ha) q hq.le]
    exact ENNReal.one_ne_top
  have hi := hf.sub (Profile.flat.full_int hN hα hβ hq.le)
  have hj := truncated_int P N α β a q
  simp only [Function.comp_def,score]
  rw [← integral_sub hj hg,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hj.sub hg).norm hi.norm
    (fun ω => ?_))
  simp only [Pi.sub_apply,Real.norm_eq_abs,truncated]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

theorem score_mono (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) {γ : ℝ} (hγ : 0 < γ) (h : γ ≤ β) (hq : 0 < q.1) :
    score P N α β q ≤ score P N α γ q := by
  have hβ := hγ.trans_le h
  have hc := div_pos hγ hβ
  have hu : γ/β ≤ 1 := (div_le_one hβ).mpr h
  have ht : Tendsto (fun a => a / (γ/β)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,zero_div] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).div_const (γ/β))
    filter_upwards [self_mem_nhdsWithin] with a ha using div_pos ha hc
  refine le_of_tendsto_of_tendsto (score_limit hN hα h₂ hβ.le hq)
    ((score_limit hN hα h₂ hγ.le hq).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  simpa only [mul_div_cancel₀ _ hβ.ne',comp_apply] using
    cutoff_mono hN hα hβ.le (show 0 < a from ha) hc hu hq.le

end NonlinearEW.Thinning
