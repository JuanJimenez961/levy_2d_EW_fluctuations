import NonlinearEW.CellApprox

/-!
# Positive polynomials in overlapping cell masses

All occurrences of a cell use the same Poisson measure. Each approximation
first refines all cells together, then takes one maximum in each part.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

open Prekopa Concentration
open scoped Classical

theorem mix_of_inMeasure {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : AEMeasurable Y P) (hx : ∀ k, Mix P (X k)) (h : TendstoInMeasure P X atTop Y) :
    Mix P Y := by
  apply mix_of_approx hm
  intro e he
  obtain ⟨k,hk⟩ := ((tendstoInMeasure_iff_measureReal_norm.mp h e he).eventually
    (gt_mem_nhds he)).exists
  refine ⟨X k, hx k, (measureReal_mono ?_).trans hk.le⟩
  intro ω hω
  rw [mem_ofPred_eq, Real.norm_eq_abs, abs_sub_comm]
  exact le_of_lt hω

lemma continuous_pair {f g : ℕ → Ω → ℝ} {u v : Ω → ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (h : TendstoInMeasure P f atTop u) (h' : TendstoInMeasure P g atTop v)
    {F : ℝ × ℝ → ℝ} (hc : Continuous F) :
    TendstoInMeasure P (fun k ω => F (f k ω, g k ω)) atTop (fun ω => F (u ω, v ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun k => (hc.measurable.comp ((hf k).prodMk (hg k))).aestronglyMeasurable)).mpr
  intro s hs
  obtain ⟨a,ha,hf'⟩ := (h.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,hg'⟩ := (h'.comp (hs.comp ha).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a ∘ b,ha.comp hb,?_⟩
  filter_upwards [hf',hg'] with ω h1 h2
  exact (hc.tendsto _).comp ((h1.comp hb.tendsto_atTop).prodMk_nhds h2)

inductive Expr where
  | const (c : ℝ≥0∞) (hc : c ≠ ∞)
  | cell (D : Set Base) (hd : MeasurableSet D) (hf : volume D ≠ ∞)
  | plus (f g : Expr)
  | times (f g : Expr)

namespace Expr
variable {w : ℝ → ℝ≥0∞} {η : ℝ≥0∞}

def eval (w : ℝ → ℝ≥0∞) : Expr → Config → ℝ≥0∞
  | const c _ => fun _ => c
  | cell D _ _ => raw w D
  | plus f g => fun m => eval w f m + eval w g m
  | times f g => fun m => eval w f m * eval w g m

theorem eval_meas (hw : Measurable w) (f : Expr) : Measurable (eval w f) := by
  induction f with
  | const => exact measurable_const
  | cell _ hd _ => exact raw_meas hw hd
  | plus _ _ hf hg => exact hf.add hg
  | times _ _ hf hg => exact hf.mul hg

omit [IsSFiniteKernel N] in
theorem eval_finite (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w)
    (hi : (∫⁻ z, w z ∂levyMeasure α) ≠ ∞) (f : Expr) :
    ∀ᵐ ω ∂P, eval w f (N ω) ≠ ∞ := by
  induction f with
  | const _ hc => exact ae_of_all _ fun _ => hc
  | cell _ hd hf => exact finite_raw hN hw hi hd hf
  | plus _ _ hf hg => exact (hf.and hg).mono fun _ h => ENNReal.add_ne_top.mpr h
  | times _ _ hf hg => exact (hf.and hg).mono fun _ h => ENNReal.mul_ne_top h.1 h.2

def sets : Expr → Finset (Set Base)
  | const .. => ∅
  | cell D .. => {D}
  | plus f g | times f g => f.sets ∪ g.sets

theorem sets_ok (f : Expr) : ∀ D ∈ f.sets, MeasurableSet D ∧ volume D ≠ ∞ := by
  induction f with
  | const => simp [sets]
  | cell D hd hf => simpa [sets] using And.intro hd hf
  | plus _ _ ih ih' | times _ _ ih ih' =>
    intro D h
    exact (Finset.mem_union.mp h).elim (ih D) (ih' D)

def approx (α β δ : ℝ) (p : Partition η) : Expr → (Fin p.n → ℝ≥0∞) → ℝ
  | const c _ => fun _ => c.toReal
  | cell D _ _ => Partition.approx α β δ p D
  | plus f g => fun y => approx α β δ p f y + approx α β δ p g y
  | times f g => fun y => approx α β δ p f y * approx α β δ p g y

theorem approx_meas (p : Partition η) (f : Expr) : Measurable (approx α β δ p f) := by
  induction f with
  | const => exact measurable_const
  | cell => exact Partition.approx_meas
  | plus _ _ hf hg => exact hf.add hg
  | times _ _ hf hg => exact hf.mul hg

theorem geometric (ha : 0 < α) (hb : 0 ≤ β) (δ : ℝ) (p : Partition η) (f : Expr) :
    Geometric (approx α β δ p f ∘ randomize α p.B) := by
  induction f with
  | const => exact Geometric.constant ENNReal.toReal_nonneg
  | cell => exact Partition.approx_geom ha hb δ
  | plus _ _ hf hg => exact hf.add hg
  | times _ _ hf hg => exact hf.mul hg

omit [IsSFiniteKernel N] in
theorem convergence (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hb : 0 ≤ β)
    (hδ : 0 < δ) (p : ∀ k, Partition (mesh α k)) (f : Expr)
    (hp : ∀ k, ∀ D ∈ f.sets, (p k).Refines D) :
    TendstoInMeasure P (fun k ω => approx α β δ (p k) f ((p k).peaks (N ω))) atTop
      (fun ω => (eval (softWeight α β δ) f (N ω)).toReal) := by
  have hm (e : Expr) (k : ℕ) :
      Measurable (fun ω => approx α β δ (p k) e ((p k).peaks (N ω))) :=
    (approx_meas (p k) e).comp ((p k).peaks_meas.comp N.measurable)
  induction f with
  | const =>
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)
  | cell D hd hf =>
    exact Partition.convergence hN ha hb hδ hd hf p (fun k => hp k D (Finset.mem_singleton_self _))
  | plus f g ih ig =>
    have h := continuous_pair (hm f) (hm g)
      (ih (fun k D hD => hp k D (Finset.mem_union_left _ hD)))
      (ig (fun k D hD => hp k D (Finset.mem_union_right _ hD))) continuous_add
    apply h.congr_right
    have hh := eval_finite hN (softWeight_meas _ _ _) (softWeight_finite ha hb hδ)
    filter_upwards [hh f,hh g] with ω hf hg
    exact (ENNReal.toReal_add hf hg).symm
  | times f g ih ig =>
    have h := continuous_pair (hm f) (hm g)
      (ih (fun k D hD => hp k D (Finset.mem_union_left _ hD)))
      (ig (fun k D hD => hp k D (Finset.mem_union_right _ hD))) continuous_mul
    exact h.congr_right (ae_of_all _ fun _ => ENNReal.toReal_mul.symm)

theorem mix (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hb : 0 ≤ β)
    (hδ : 0 < δ) (f : Expr) :
    Mix P (fun ω => (eval (softWeight α β δ) f (N ω)).toReal) := by
  choose p hp using fun k => Partition.exists_refinement f.sets f.sets_ok (mesh_pos α k)
  apply mix_of_inMeasure (((eval_meas (softWeight_meas _ _ _) f).comp
    N.measurable).ennreal_toReal.aemeasurable) _ (convergence hN ha hb hδ p f hp)
  intro k
  have hg := geometric (zero_lt_one.trans ha) hb δ (p k) f
  exact mix_largest hN (zero_lt_one.trans ha) (p k).meas
    (fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((p k).small i))
    (p k).disj (approx_meas _ _) hg.cont hg.convex


end Expr
end NonlinearEW.Cells
