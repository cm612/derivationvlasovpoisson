module

public import RepulsiveChaos.Infra.Convex.Defs
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Sequences

/-! Compactness of normalized convex 1-Lipschitz functions in the topology
of uniform convergence on compact sets. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped Topology

private theorem pointwiseConvex_closed (d : ℕ) :
    IsClosed {f : Space d → ℝ | ConvexOn ℝ univ f} := by
  have he : {f : Space d → ℝ | ConvexOn ℝ univ f} =
      ⋂ x : Space d, ⋂ y : Space d, ⋂ a : ℝ, ⋂ b : ℝ,
        ⋂ (_ : 0 ≤ a), ⋂ (_ : 0 ≤ b), ⋂ (_ : a+b=1),
        {f | f (a • x + b • y) ≤ a * f x + b * f y} := by
    ext f
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h x y a b ha hb hab =>
      h.2 (mem_univ _) (mem_univ _) ha hb hab,
      fun h => ⟨convex_univ, fun x _ y _ a b ha hb hab => h x y a b ha hb hab⟩⟩
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (continuous_apply _)
      ((continuous_const.mul (continuous_apply x)).add (continuous_const.mul (continuous_apply y)))

private theorem pointwiseLip_closed (d : ℕ) :
    IsClosed {f : Space d → ℝ | LipschitzWith 1 f} := by
  have he : {f : Space d → ℝ | LipschitzWith 1 f} =
      ⋂ x : Space d, ⋂ y : Space d, {f | dist (f x) (f y) ≤ dist x y} := by
    ext f
    simp [lipschitzWith_iff_dist_le_mul]
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const

private theorem normalized_pointwise_compact (d : ℕ) :
    IsCompact {f : Space d → ℝ | ConvexLip f ∧ f 0 = 0} := by
  let S : Set (Space d → ℝ) := {f | ConvexLip f ∧ f 0 = 0}
  have hc : IsClosed S :=
    ((pointwiseConvex_closed d).inter (pointwiseLip_closed d)).inter
      (isClosed_eq (continuous_apply 0) continuous_const)
  refine (isCompact_univ_pi fun x : Space d => isCompact_Icc (a := -‖x‖) (b := ‖x‖)).of_isClosed_subset hc ?_
  intro f hf x _
  have h := hf.1.2.dist_le_mul x 0
  simpa only [hf.2, dist_zero_right, NNReal.coe_one, one_mul, Real.norm_eq_abs, abs_le, mem_Icc] using h

theorem normalized_compact (d : ℕ) :
    IsCompact {f : C(Space d, ℝ) | ConvexLip f ∧ f 0 = 0} := by
  let S : Set C(Space d, ℝ) := {f | ConvexLip f ∧ f 0 = 0}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have h : ContinuousMap.toFun '' S = {f : Space d → ℝ | ConvexLip f ∧ f 0 = 0} := by
      ext f
      constructor
      · rintro ⟨F,hF,rfl⟩
        exact hF
      · intro h
        exact ⟨⟨f,h.1.2.continuous⟩,h,rfl⟩
    rw [h]
    exact normalized_pointwise_compact d
  · intro x
    refine Metric.equicontinuousAt_iff.2 (fun ε hε => ⟨ε,hε,fun y hy F => ?_⟩)
    have h := F.property.1.2.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, dist_comm x y] at h
    exact h.trans_lt hy

theorem normalized_subsequence {d : ℕ} (φn : ℕ → Space d → ℝ)
    (hn : ∀ n, ConvexLip (φn n)) (h0 : ∀ n, φn n 0 = 0) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧ φ 0 = 0 ∧
      ∃ l : ℕ → ℕ, StrictMono l ∧
        ∀ R : ℝ, TendstoUniformlyOn (fun k => φn (l k)) φ atTop (Metric.closedBall 0 R) := by
  let F (n : ℕ) : C(Space d, ℝ) := ⟨φn n,(hn n).2.continuous⟩
  obtain ⟨φ,hφ,l,hl,hlim⟩ := (normalized_compact d).tendsto_subseq (x := F) (fun n => ⟨hn n,h0 n⟩)
  refine ⟨φ,hφ.1,hφ.2,l,hl,fun R => ?_⟩
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim) _ (isCompact_closedBall _ _)

end RepulsiveChaos.ConvexProof
