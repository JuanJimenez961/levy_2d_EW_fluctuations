import NonlinearEW.ExpansionBand

/-! Completion of nested compensated integrals by the Pythagorean identity. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {V : ℕ → Ω → ℝ} {B : ℝ≥0∞}

def energy (P : Measure Ω) (X : Ω → ℝ) := ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P

lemma energy_eq {X : Ω → ℝ} (h : AEStronglyMeasurable X P) :
    energy P X = eLpNorm X 2 P ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) h,
    ← ENNReal.rpow_mul_natCast]
  norm_num [energy, ENNReal.rpow_two]

lemma energy_mem {X : Ω → ℝ} (h : Measurable X) (he : energy P X ≠ ∞) :
    MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
  refine ⟨(h.pow_const 2).aestronglyMeasurable,?_⟩
  exact hasFiniteIntegral_iff_eNorm.mpr (by simpa only [eNorm_pow,energy] using he.lt_top)

structure Approximation (P : Measure Ω) (V : ℕ → Ω → ℝ) (X : Ω → ℝ) : Prop where
  mem : MemLp X 2 P
  terms : ∀ n, MemLp (V n) 2 P
  conv : Tendsto (fun n => eLpNorm (V n - X) 2 P) atTop (𝓝 0)

lemma l2_limit (hV : ∀ n, Measurable (V n)) (hB : B ≠ ∞) (hb : ∀ n, energy P (V n) ≤ B)
    (h : ∀ n m, m ≤ n → energy P (V n - V m) + energy P (V m) = energy P (V n)) :
    ∃ X, Approximation P V X := by
  have hf (n : ℕ) := ne_top_of_le_ne_top hB (hb n)
  have hi (n : ℕ) := energy_mem (hV n) (hf n)
  let X := fun n => MemLp.toLp (V n) (hi n)
  let s := fun n => (energy P (V n)).toReal
  have hs (n m : ℕ) (hm : m ≤ n) : dist (X n) (X m) ^ 2 + s m = s n := by
    have he := h n m hm
    have hd := (ENNReal.add_ne_top.mp (he.trans_ne (hf n))).1
    have he' := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add hd (hf m),energy_eq ((hi n).sub (hi m)).aestronglyMeasurable,
      ENNReal.toReal_pow] at he'
    rw [Lp.dist_def, eLpNorm_congr_ae ((hi n).coeFn_toLp.sub (hi m).coeFn_toLp)]
    exact he'
  have hmono : Monotone s := fun m n hmn =>
    le_of_le_of_eq (le_add_of_nonneg_left (sq_nonneg _)) (hs n m hmn)
  have hbb : BddAbove (range s) := ⟨B.toReal,forall_mem_range.mpr fun n =>
    ENNReal.toReal_mono hB (hb n)⟩
  have hc : CauchySeq X := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε he
    have hu := (tendsto_atTop_ciSup hmono hbb).eventually
      (lt_mem_nhds (show (⨆ i, s i)-ε^2 < ⨆ i, s i from sub_lt_self _ (by positivity)))
    obtain ⟨m,hm⟩ := hu.exists
    refine ⟨m,fun n hn => ?_⟩
    have ht := le_ciSup hbb n
    change (⨆ i, s i)-ε^2 < s m at hm
    nlinarith [hs n m hn,dist_nonneg (x:=X n) (y:=X m)]
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Y,Lp.memLp Y,hi,?_⟩
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm X Y (Lp.memLp Y)).mp
    (by rw [Lp.toLp_coeFn];exact hY)
  exact hl.congr' (Eventually.of_forall fun n =>
    eLpNorm_congr_ae ((hi n).coeFn_toLp.sub (EventuallyEq.rfl)))

end NonlinearEW.Sharp.Expansion
