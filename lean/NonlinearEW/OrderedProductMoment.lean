import NonlinearEW.OrderedBlocks

/-!
# Second moments of block products

The product and each additional ordered term supported on later times
are square integrable. Their second moments factor by independence.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (Plane Setup Control Slab area strictMass totalMass fixedUpper fromLog)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat blockTerm Arrangement.layer Arrangement.patch
variable {α β κ τ M L a t b K d : ℝ}
  {n k l i j m J : ℕ} {x : Plane} {s r : ℝ} {F : Path Plane → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
  (h : Arrangement α β κ t M K b) (hN : SatisfiesMecke N P (intensity 2 α))

section
variable {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem independent_square (h : IndepFun X Y P) (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    MemLp (fun ω => X ω * Y ω) 2 P ∧
      v P (fun ω => X ω * Y ω) = v P X * v P Y := by
  have h₂ : IndepFun (fun ω => X ω ^ 2) (fun ω => Y ω ^ 2) P :=
    h.comp (measurable_id.pow_const (2:ℕ)) (measurable_id.pow_const (2:ℕ))
  have hi := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  have hj := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy
  refine ⟨(memLp_two_iff_integrable_sq
    (hx.aestronglyMeasurable.mul hy.aestronglyMeasurable)).mpr ?_,?_⟩
  · simp only [Pi.mul_apply,mul_pow]
    exact h₂.integrable_mul hi hj
  · simp only [v,mul_pow]
    exact h₂.integral_mul_eq_mul_integral hi.1 hj.1

lemma centered_square (h : Centered P X) : MemLp X 2 P :=
  (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr h.second

lemma centered_shifted (h : Centered P X) :
    MemLp (fun ω => 1 + X ω) 2 P ∧ v P (fun ω => 1 + X ω) = 1 + v P X := by
  refine ⟨(memLp_const _).add (centered_square h),?_⟩
  have he (x : ℝ) : (1+x)^2 = (1 + 2*x) + x^2 := by ring
  simp only [v,he]
  rw [integral_add ((integrable_const _).fun_add (h.int.const_mul _)) h.second,
    integral_add (integrable_const _) (h.int.const_mul _),integral_const_mul,h.zero]
  simp

end

namespace Arrangement

theorem product_square (x : Plane) (m J : ℕ) :
    MemLp (productOf (h.rowSum hN x m) J) 2 P ∧
      v P (productOf (h.rowSum hN x m) J) = vProduct P (h.rowSum hN x m) 1 J := by
  induction J with
  | zero =>
    rw [productOf_zero]
    exact ⟨memLp_const _,by simp [v,vProduct]⟩
  | succ J ih =>
    have hd := (h.row_local hN x m J).mono (slit_meas ..)
      (B:=future (cutAt t K J)) (fun _ hz => hz.1)
    have he := h.product_indep hN x m J ((Determined.const 1).add hd)
    have hm := centered_shifted (h.row_centered hN x m J)
    have hh := independent_square he ih.1 hm.1
    rw [productOf_succ]
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [ih.2,hm.2]
    simp only [vProduct,Finset.prod_range_succ,one_mul]

end Arrangement

namespace Witness

variable (w : Witness α β (globalCap β M t) b t (entryTime t a K) x k F)

theorem with_layer (ha : 0 < a) (hat : a ≤ t) (n : ℕ) :
    ⇑((w.append h hat (h.square ha x n)).sq.variableL2 hN) =ᵐ[P]
      fun ω => w.sq.variableL2 hN ω * h.layer hN ha x n ω := by
  have hi := block_interval (n:=n) (M:=M) (b:=b) (K:=K) (t:=t) (x:=x)
    h.alpha ha h.beta
  have hg := hi.mono (B:=past (entryTime t a K)) (fun _ hz => hz.2)
  exact (w.sq.same_horizon (h.square ha x n) hN w.late hg (entryTime_lt ha ..).le).trans
    (EventuallyEq.rfl.mul (h.layer_ae hN ha x n).symm)

theorem independent_layer (ha : 0 < a) (n : ℕ) :
    IndepFun (w.sq.variableL2 hN) (h.layer hN ha x n) P :=
  (w.sq.determined hN w.late).indep (h.layer_local hN ha x n) hN
    (measurableSet_lt measurable_const measurable_fst) (measurable_fst measurableSet_Ioo)
    (Set.disjoint_left.mpr fun z hz hz' => lt_asymm (show entryTime t a K < z.1 from hz) hz'.2)

theorem v_layer (ha : 0 < a) (hat : a ≤ t) (n : ℕ) :
    v P ((w.append h hat (h.square ha x n)).sq.variableL2 hN) =
      v P (w.sq.variableL2 hN) * v P (h.layer hN ha x n) := by
  refine Eq.trans ?_ (independent_square (w.independent_layer h hN ha n)
    (Lp.memLp _) (centered_square (h.layer_centered hN ha x n))).2
  exact integral_congr_ae ((w.with_layer h hN ha hat n).pow_const 2)

theorem product_integrable {Y : Ω → ℝ} (hy : MemLp Y 2 P)
    (w : Witness α β (globalCap β M t) b t (cutAt t K J) x k F) (m : ℕ) :
    Integrable (fun ω => (w.sq.variableL2 hN ω * productOf (h.rowSum hN x m) J ω) * Y ω) P := by
  have he := h.product_indep hN x m J (w.sq.determined hN w.late)
  exact (independent_square he.symm (Lp.memLp _) (h.product_square hN x m J).1).1.integrable_mul hy

end Witness
end NonlinearEW.Ordered
