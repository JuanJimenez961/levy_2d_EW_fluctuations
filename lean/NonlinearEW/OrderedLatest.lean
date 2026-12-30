import NonlinearEW.OrderedResponse

/-!
# Recursion at the latest visit

When a new deterministic visit is the latest one it supplies the free
term of the last heat interval. Otherwise the next Poisson integration
is later. The two cases give a recursion for the mixed differences over
all ordered rows, with no combinatorial multiplicities.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma response_zero (q : ℝ × (Fin d → ℝ)) (p : Path (Fin d → ℝ)) :
    response N P α w s g c H 0 q p =
      ∫ ω, profileVersion α w s g c q (N ω) * H (N ω) ∂P := by
  rw [response_on q (show between s 0 q.1 p from trivial)]
  simp only [Finset.range_zero,D_empty]

lemma HeatData.response_initial (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1) (p : Path (Fin d → ℝ)) :
    response N P α w s g c H 0 q p =
      (g q).toReal * (∫ ω, H (N ω) ∂P) + ∫ v, (link heat w s q v).toReal *
        response N P α w s g c (diff v H) 0 (v.1,v.2.1) p ∂intensity d α := by
  have he := interval_duality (F:=fun _ => 1) h hN measurable_const
    (fun _ _ _ => rfl) (integrable_const _) hH hb q hq
  simp only [response_zero,one_mul] at he ⊢
  exact he

lemma HeatData.response_factor (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) {z : Atom (Fin d → ℝ)} (q : ℝ × (Fin d → ℝ))
    (hz : s < z.1) (ht : z.1 < q.1) (hp : between s n z.1 p)
    (H : Env (Fin d → ℝ) → ℝ) :
    response N P α w s g c H (n+1) q (push z p) =
      (w z.2.2).toReal * ∫ ω,
        D (profileVersion α w s g c (z.1,z.2.1)) (range n) p (N ω) *
        profileVersion α w z.1 (kprof heat z.1 z.2.1) c q (N ω) *
        D H (range (n+1)) (push z p) (N ω) ∂P := by
  have hp' : between s (n+1) q.1 (push z p) := ⟨⟨hz,ht⟩,hp⟩
  rw [response_on _ hp',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.D_latest hN q hz ht hp] with ω he
  rw [he]
  ring

lemma HeatData.response_latest_on (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (q : ℝ × (Fin d → ℝ)) (z : Atom (Fin d → ℝ)) (hz : s < z.1)
    (ht : z.1 < q.1) (hp : between s n z.1 p) :
    response N P α w s g c H (n+1) q (push z p) =
      (link heat w s q z).toReal * response N P α w s g c (diff z H) n (z.1,z.2.1) p +
      ∫ v, (link heat w s q v).toReal *
        response N P α w s g c (diff v H) (n+1) (v.1,v.2.1) (push z p)
          ∂intensity d α := by
  let F := D (profileVersion α w s g c (z.1,z.2.1)) (range n) p
  let G := D H (range (n+1)) (push z p)
  have hm : Measurable (profileVersion α w s g c (z.1,z.2.1)) :=
    (measurable_profileVersion α h.meas s c h.harmonic.measurable).comp
      (measurable_const.prodMk measurable_id)
  have hf : Measurable F := (measurable_D hm _).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := (measurable_D hH _).comp (measurable_const.prodMk measurable_id)
  have hpast : Past z.1 F := fun u m hu => D_invariant _ _ u
    (fun r => profileVersion_add_dirac α w s g c (z.1,z.2.1) u r hu.le) m
  have he := interval_duality (h.restart z) hN hf hpast (h.D_integrable hN _ hz.le hp) hG
    (fun m => D_bound hb _ _ m) q ht.le
  rw [h.response_factor hN q hz ht hp H,he,mul_add]
  congr 1
  · rw [response_on _ hp]
    have hl : link heat w s q z = w z.2.2 * kprof heat z.1 z.2.1 q :=
      ite_eq_left ⟨hz,ht⟩
    rw [hl,ENNReal.toReal_mul,mul_assoc]
    simp only [F,G,D_succ]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : z.1 < v.1
    · have hl : link heat w z.1 q v = link heat w s q v := by
        simp only [link,hv,hz.trans hv,true_and]
      rw [h.response_factor hN (v.1,v.2.1) hz hv hp (diff v H),hl]
      simp only [G,F,D_diff]
      ring
    · have hp' : ¬between s (n+1) v.1 (push z p) := fun h => hv h.1.2
      rw [response_off _ hp']
      simp [link,hv]

theorem HeatData.response_latest (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hH : Measurable H) (hb : ∀ m, |H m| ≤ B)
    (q : ℝ × (Fin d → ℝ)) (n : ℕ) (p : Path (Fin d → ℝ)) :
    response N P α w s g c H (n+1) q p =
      (link heat w s q (p 0)).toReal *
        response N P α w s g c (diff (p 0) H) n ((p 0).1,(p 0).2.1) (rest p) +
      ∫ v, (link heat w s q v).toReal *
        response N P α w s g c (diff v H) (n+1) (v.1,v.2.1) p ∂intensity d α := by
  by_cases hp : between s (n+1) q.1 p
  · have he := h.response_latest_on hN hH hb q (p 0) hp.1.1 hp.1.2 hp.2
    rw [show push (p 0) (rest p) = p by funext i; cases i <;> rfl] at he
    exact he
  · rw [response_off _ hp]
    have hz : (link heat w s q (p 0)).toReal *
        response N P α w s g c (diff (p 0) H) n ((p 0).1,(p 0).2.1) (rest p) = 0 := by
      by_cases hv : s < (p 0).1 ∧ (p 0).1 < q.1
      · rw [response_off _ (show ¬between s n (p 0).1 (rest p) from fun h => hp ⟨hv,h⟩),mul_zero]
      · simp [link,hv]
    rw [hz,zero_add]
    refine (Eq.trans (integral_congr_ae ?_) (integral_zero (μ:=intensity d α) _ _)).symm
    filter_upwards with v
    by_cases hv : v.1 < q.1
    · rw [response_off _ (show ¬between s (n+1) v.1 p from fun h => hp (between_mono h hv.le)),
        mul_zero]
    · simp [link,hv]

end NonlinearEW.Ordered
