import NonlinearEW.Flat

/-!
# The one-dimensional Prékopa–Leindler inequality on a compact interval

Quantiles are used for both measures. Differentiating the primitive of the
third function along the interpolated quantile avoids a change of variables.
-/
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Prekopa
variable {a b p q : ℝ}


def mass (a b : ℝ) (f : ℝ → ℝ) := ∫ x in a..b, f x

theorem primitive_cont (hab : a < b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x => mass a x f) (Icc a b) := by
  have hi : IntegrableOn f (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hc.integrableOn_Icc
  simpa only [mass, uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval hi

theorem primitive_deriv {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) {x : ℝ}
    (hx : x ∈ Ioo a b) : HasDerivAt (fun u => mass a u f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))

theorem mass_pos (hab : a < b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < f x) : 0 < mass a b f := by
  have h : StrictMonoOn (fun u => mass a u f) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (primitive_cont hab hc)
    rw [interior_Icc]
    intro x hx
    rw [(primitive_deriv hc hx).deriv]
    exact hp _ (Ioo_subset_Icc_self hx)
  simpa [mass] using h (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem quantile (hab : a < b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < f x) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Icc 0 1) ∧ T 0 = a ∧ T 1 = b ∧
      MapsTo T (Icc 0 1) (Icc a b) ∧ MapsTo T (Ioo 0 1) (Ioo a b) ∧
      ∀ s ∈ Ioo 0 1, HasDerivAt T (mass a b f / f (T s)) s := by
  let F := fun x => mass a x f / mass a b f
  have hm := mass_pos hab hc hp
  have hFa : F a = 0 := by simp [F, mass]
  have hFb : F b = 1 := div_self hm.ne'
  have hFc : ContinuousOn F (Icc a b) := (primitive_cont hab hc).div_const _
  have hFd : ∀ x ∈ Ioo a b, HasDerivAt F (f x / mass a b f) x :=
    fun _ hx => (primitive_deriv hc hx).div_const _
  have hFm : StrictMonoOn F (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hFc
    rw [interior_Icc]
    intro x hx
    rw [(hFd _ hx).deriv]
    exact div_pos (hp _ (Ioo_subset_Icc_self hx)) hm
  have hs : SurjOn F (Icc a b) (Icc 0 1) := by
    simpa only [SurjOn, hFa, hFb] using intermediate_value_Icc hab.le hFc
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  let T := invFunOn F (Icc a b)
  have ht : MapsTo T (Icc 0 1) (Icc a b) := hs.mapsTo_invFunOn
  have hr : RightInvOn T F (Icc 0 1) := hs.rightInvOn_invFunOn
  have he : F '' Icc a b = Icc 0 1 := by
    refine Subset.antisymm ?_ hs
    rintro _ ⟨x,hx,rfl⟩
    rw [← hFa, ← hFb]
    exact ⟨hFm.monotoneOn ha hx hx.1, hFm.monotoneOn hx hb hx.2⟩
  let e := (hFm.orderIso F _).trans (Set.orderIsoOfEq _ _ he)
  have ht' : ContinuousOn T (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.symm.continuous).congr ?_
    intro y
    apply hFm.injOn (e.symm y).property (ht y.property)
    exact (congrArg Subtype.val (e.apply_symm_apply y)).trans (hr y.property).symm
  have hi : MapsTo T (Ioo 0 1) (Ioo a b) := by
    intro s h
    have h1 := Ioo_subset_Icc_self h
    refine ⟨(hFm.lt_iff_lt ha (ht h1)).mp ?_, (hFm.lt_iff_lt (ht h1) hb).mp ?_⟩
    · rw [hFa, hr h1]; exact h.1
    · rw [hFb, hr h1]; exact h.2
  refine ⟨T, ht', ?_, ?_, ht, hi, ?_⟩
  · rw [← hFa]
    exact hFm.injOn.leftInvOn_invFunOn ha
  · rw [← hFb]
    exact hFm.injOn.leftInvOn_invFunOn hb
  intro s h
  have H := Icc_mem_nhds h.1 h.2
  rw [← inv_div]
  exact HasDerivAt.of_local_left_inverse (ht'.continuousAt H) (hFd _ (hi h))
    (div_pos (hp _ (ht (Ioo_subset_Icc_self h))) hm).ne' (mem_of_superset H fun _ hu => hr hu)


lemma transport_lower {f g A B h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : p+q = 1)
    (hf : 0 < f) (hg : 0 < g) (ha : 0 < A) (hb : 0 < B) (hh : f^p * g^q ≤ h) :
    A^p * B^q ≤ h * (p*(A/f) + q*(B/g)) := by
  calc
    _ = f^p * g^q * ((A/f)^p * (B/g)^q) := by
      rw [Real.div_rpow ha.le hf.le, Real.div_rpow hb.le hg.le]
      have := Real.rpow_pos_of_pos hf p
      have := Real.rpow_pos_of_pos hg q
      field_simp
    _ ≤ _ := mul_le_mul hh (Real.geom_mean_le_arith_mean2_weighted hp hq
        (by positivity) (by positivity) hw) (by positivity) ((by positivity : 0 ≤ f^p*g^q).trans hh)

/-- One-dimensional Prékopa–Leindler for continuous positive densities on an interval. -/
theorem interval (hab : a < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : p+q = 1)
    {f g h : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hf' : ∀ x ∈ Icc a b, 0 < f x)
    (hg' : ∀ x ∈ Icc a b, 0 < g x)
    (hmix : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x ^ p * g y ^ q ≤ h (p*x + q*y)) :
    mass a b f ^ p * mass a b g ^ q ≤ mass a b h := by
  obtain ⟨T,tc,ta,tb,tm,ti,td⟩ := quantile hab hf hf'
  obtain ⟨U,uc,ua,ub,um,ui,ud⟩ := quantile hab hg hg'
  let v := fun s => p*T s + q*U s
  let M := mass a b f ^ p * mass a b g ^ q
  let K := fun s => mass a (v s) h - M*s
  have vm : MapsTo v (Icc 0 1) (Icc a b) :=
    fun _ hs => convex_Icc a b (tm hs) (um hs) hp hq hw
  have vi : MapsTo v (Ioo 0 1) (Ioo a b) :=
    fun _ hs => convex_Ioo a b (ti hs) (ui hs) hp hq hw
  have vc : ContinuousOn v (Icc 0 1) :=
    (continuousOn_const.mul tc).add (continuousOn_const.mul uc)
  have kc : ContinuousOn K (Icc 0 1) :=
    ((primitive_cont hab hh).comp vc vm).sub (continuousOn_const.mul continuousOn_id)
  have kd : ∀ s ∈ Ioo 0 1,
      HasDerivAt K (h (v s)*(p*(mass a b f / f (T s)) + q*(mass a b g / g (U s))) - M) s := by
    intro s hs
    have vd := ((td _ hs).const_mul p).add ((ud _ hs).const_mul q)
    have h1 := (primitive_deriv hh (vi hs)).comp s vd
    simpa only [mul_one] using! h1.sub ((hasDerivAt_id' s).const_mul M)
  have km : MonotoneOn K (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) kc
    · rw [interior_Icc]
      exact fun s hs => (kd _ hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(kd _ hs).deriv]
      have tx := tm (Ioo_subset_Icc_self hs)
      have ux := um (Ioo_subset_Icc_self hs)
      exact sub_nonneg.mpr (transport_lower hp hq hw (hf' _ tx) (hg' _ ux) (mass_pos hab hf hf')
        (mass_pos hab hg hg') (hmix _ tx _ ux))
  have e := km (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have v0 : v 0 = a := by simp only [v, ta, ua, ← add_mul, hw, one_mul]
  have v1 : v 1 = b := by simp only [v, tb, ub, ← add_mul, hw, one_mul]
  simpa [K, v0, v1, M, mass, sub_nonneg] using e

end NonlinearEW.Prekopa
