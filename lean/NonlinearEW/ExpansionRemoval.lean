import NonlinearEW.ExpansionOrthogonal

/-! The first integral and the restricted second integral with no lower cutoff. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)

lemma q_nested {c : ℝ} (hc : c ≤ a) (α b : ℝ) (z : Z) :
    q D α a b z = 0 ∨ q D α a b z = q D α c b z := by
  by_cases hz : z.2.2 ∈ Ioc a b
  · have hz' : z.2.2 ∈ Ioc c b := ⟨hc.trans_lt hz.1,hz.2⟩
    simp [q,Stein.product,mark,hz,hz']
  · simp [q,Stein.product,mark,hz]

lemma kept_nested {c : ℝ} (hc : c ≤ a) (α β b δ : ℝ) (z y : Z) :
    kept D α β a b δ z y = 0 ∨ kept D α β a b δ z y = kept D α β c b δ z y := by
  by_cases hz : z.2.2 ∈ Ioc a b
  · by_cases hy : y.2.2 ∈ Ioc a b
    · have hz' : z.2.2 ∈ Ioc c b := ⟨hc.trans_lt hz.1,hz.2⟩
      have hy' : y.2.2 ∈ Ioc c b := ⟨hc.trans_lt hy.1,hy.2⟩
      right
      simp only [kept,K,link,delay,q,Stein.product,mark,weight,indicator_of_mem hz,
        indicator_of_mem hz',indicator_of_mem hy,indicator_of_mem hy']
    · left
      simp [kept,K,link,weight,hy]
  · left
    simp [kept,K,q,Stein.product,mark,hz]

def linearSequence (N : Kernel Ω Z) (α b : ℝ) (n : ℕ) (ω : Ω) :=
  J D α (Cutoff.level b n) b (N ω)

def secondSequence (N : Kernel Ω Z) (α β b δ : ℝ) (n : ℕ) (ω : Ω) :=
  double α (kept D α β (Cutoff.level b n) b δ) (N ω)

include hN hα h₂ in
theorem linear_limit (hb : 0 < b) :
    ∃ X, Approximation P (linearSequence D N α b) X := by
  have hm (n : ℕ) : Ordered.Domain (intensity 2 α) (q D α (Cutoff.level b n) b) :=
    ⟨q_meas D α _ _,q_int D hα h₂ (Cutoff.level_pos hb n) (Cutoff.level_le hb.le n),
      (memLp_two_iff_integrable_sq (q_meas D α _ _).aestronglyMeasurable).mpr
        (q_square D hα h₂ (Cutoff.level_pos hb n) (Cutoff.level_le hb.le n)).1⟩
  refine l2_limit (fun n => J_meas D α _ _) (B:=ENNReal.ofReal (varCut D α b))
    ENNReal.ofReal_ne_top (fun n => ?_) (fun n m h =>
      single_orthogonal hN (hm n) (hm m) (q_nested D (Cutoff.level_anti hb.le h) α b))
  refine (single_energy hN (hm n)).trans_le ?_
  have hs := q_square D hα h₂ (Cutoff.level_pos hb n) (Cutoff.level_le hb.le n)
  unfold energy
  simp_rw [← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hs.1 (ae_of_all _ (fun _ => sq_nonneg _)),hs.2]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (varCut_nn D hα h₂ (Cutoff.level_pos hb n).le))

include hN hα h₂ hβ hM hlim hδ hd hmax in
theorem second_limit (hb : 0 < b) :
    ∃ X, Approximation P (secondSequence D N α β b δ) X := by
  have hl (n : ℕ) := kept_pair D hα h₂ hβ (Cutoff.level_pos hb n) (Cutoff.level_le hb.le n) δ
  have he (n : ℕ) := (pairEnergy_eq (hl n)).trans_le (kept_energy D hα h₂ hβ
    (Cutoff.level_pos hb n) (Cutoff.level_le hb.le n) hM hlim hδ hd hmax)
  have hf (n : ℕ) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he n)
  exact l2_limit (fun n => double_meas α (hl n).meas) ENNReal.ofReal_ne_top
    (fun n => (double_energy hN (hl n) (hf n)).trans_le (he n))
    (fun n m h => double_orthogonal hN (hl n) (hl m) (hf n) (hf m)
      (kept_nested D (Cutoff.level_anti hb.le h) α β b δ))

end NonlinearEW.Sharp.Expansion
