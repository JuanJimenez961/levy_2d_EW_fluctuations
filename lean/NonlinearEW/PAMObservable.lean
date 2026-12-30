import NonlinearEW.PAMBudget

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-- The observable is a function of the PAM value. It can have linear growth.
The response is characterized by its global quadratic Taylor inequality. -/
structure Response where
  f : ℝ → ℝ
  df : ℝ → ℝ
  C : ℝ
  nn : 0 ≤ C
  lip : ∀ x y, |f x-f y| ≤ C * |x-y|
  bdd : ∀ x, |df x| ≤ C
  meas : Measurable df
  taylor : ∀ x y, |f x - f y - df y * (x-y)| ≤ C * |x-y|^2

namespace Response
variable (f : Response)

theorem measurable : Measurable f.f := by
  have hh : LipschitzWith ⟨f.C,f.nn⟩ f.f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq,Real.dist_eq]; exact f.lip x y
  exact hh.continuous.measurable

theorem taylor_p (hp : 1≤p) (hp' : p≤2) (x y : ℝ) :
    |f.f x - f.f y - f.df y * (x-y)| ≤ 2*f.C * |x-y|^p := by
  have hn := f.nn
  rcases le_total |x-y| 1 with h|h
  · apply (f.taylor x y).trans
    by_cases he : x-y=0
    · simp [he,Real.zero_rpow (by linarith : p≠0)]
    have hpow := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr he) h hp'
    rw [Real.rpow_two] at hpow
    exact mul_le_mul (by linarith) hpow (sq_nonneg _) (by positivity)
  · have hpow := Real.rpow_le_rpow_of_exponent_le h hp
    rw [Real.rpow_one] at hpow
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,two_mul,add_mul]
    exact add_le_add ((f.lip x y).trans (mul_le_mul_of_nonneg_left hpow hn))
      (mul_le_mul (f.bdd _) hpow (abs_nonneg _) hn)

private lemma pair_pow (hp : 1≤p) (hp2 : p≤2) (x y : ℝ) :
    |x-y|^p ≤ 2 * (|x|^p + |y|^p) := by
  have h0 := zero_le_one.trans hp
  have h := sub_power_bound x (-y) hp hp2
  rw [← sub_eq_add_neg,eNorm_neg,Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,
    Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h0,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h0,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

def charge (v u b x y p : ℝ) := |v-u| + |y-x| + |u-b-x| + 4*|u-b|^p

private theorem paired (hp : 1≤p) (hp2 : p≤2)
    (v u b x y v' u' b' x' y' : ℝ) :
    |f.f (v-v') - f.f (b-b') - f.df (b-b') * (y-y')| ≤
       f.C * (charge v u b x y p + charge v' u' b' x' y' p) := by
  have h0 := f.nn
  have hv := f.lip (v-v') (u-u')
  rw [show v-v'-(u-u') = (v-u)-(v'-u') by ring] at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) h0)
  have hx := f.taylor_p hp hp2 (u-u') (b-b')
  have hpw := pair_pow hp hp2 (u-b) (u'-b')
  rw [show (u-b)-(u'-b') = u-u'-(b-b') by ring] at hpw
  have hx' := hx.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
  have hy : |f.df (b-b') * ((u-u'-(b-b'))-(y-y'))| ≤
      f.C * ((|u-b-x|+|u'-b'-x'|)+(|y-x|+|y'-x'|)) := by
    rw [abs_mul,show (u-u'-(b-b'))-(y-y') =
       ((u-b-x)-(u'-b'-x'))-((y-x)-(y'-x')) by ring]
    exact mul_le_mul (f.bdd _) ((abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _)))
      (abs_nonneg _) h0
  have hab := (abs_add_le (f.f (v-v')-f.f (u-u') +
      (f.f (u-u')-f.f (b-b')-f.df (b-b')*(u-u'-(b-b'))))
      (f.df (b-b')*((u-u'-(b-b'))-(y-y')))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hv' hx')) hy)
  refine le_trans (le_of_eq ?_) (hab.trans_eq ?_)
  · congr 1; ring
  · unfold charge; ring

/-- Endpoint estimate for either sign of the initial data and a
nonlinear observable. No upper cutoff remains on the left. -/
theorem error (m n : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ENNReal.ofReal |f.f ((m.top α β a (N ω) q).toReal - (n.top α β a (N ω) q).toReal)
          - f.f (m.real q - n.real q) - f.df (m.real q - n.real q) *
          (m.first α (weightTop β a) (N ω) q - n.first α (weightTop β a) (N ω) q)| ∂P) ≤
      ENNReal.ofReal (f.C * (amount m α β p T + amount n α β p T)) := by
  have hb := fun r => budget_bound r hN hα hβ ha ha1 hp hp2 hc q hq ht
  have hn := fun r => amount_nn r hα hβ hp hp2 (hq.trans ht)
  rw [ENNReal.ofReal_mul f.nn, ENNReal.ofReal_add (hn _) (hn _)]
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add (hb m) (hb n)))
  have hme : Measurable fun ω => ENNReal.ofReal (m.budget α β a p (N ω) q) :=
    (budget_meas m q).ennreal_ofReal
  rw [← lintegral_add_left hme, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← ENNReal.ofReal_add (budget_nn m _ _ _ _ _ _) (budget_nn n _ _ _ _ _ _),
    ← ENNReal.ofReal_mul f.nn]
  apply ENNReal.ofReal_le_ofReal
  exact f.paired (hα.trans hp).le hp2.le _ (m.band α β a (N ω) q).toReal _
    (m.first α (weight β a (cutHeight β)) (N ω) q) _ _ (n.band α β a (N ω) q).toReal _
    (n.first α (weight β a (cutHeight β)) (N ω) q) _

end Response

end White
end NonlinearEW
