module

public import ChaosF.Section6.PredDefs
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace ChaosF.S7

open Set MeasureTheory S6

/-- A coarse edge event is measurable, since projection along the compact
time interval preserves closedness. -/
theorem coarse_edge_measurable (F : Pred) {N : ℕ} {s pad Cf cf : ℝ}
    (hF : F.E.Good pad Cf cf) (hs : s ∈ paddedWindow F.E.T pad)
    (ht : Icc F.α F.θ ⊆ paddedWindow F.E.T pad) (A : ℝ) (i j : Fin N) :
    MeasurableSet {Z : Config N | (F.cgraph s Z A).Adj i j} := by
  let Tm := Icc F.α F.θ
  have : CompactSpace Tm := isCompact_iff_compactSpace.mp isCompact_Icc
  have hp (k : Fin N) : Continuous (fun p : Config N × Tm => F.path s p.1 k p.2) := by
    let g (p : Config N × Tm) : ℝ × ℝ × Phase := (p.2,s,p.1 k)
    have hg : Continuous g := by unfold g; fun_prop
    exact hF.flow.joint_continuous.comp_continuous hg
      (fun p => ⟨ht p.2.2,hs,mem_univ _⟩)
  have he (k l : Fin N) :
      MeasurableSet {Z : Config N | ∃ t ∈ Tm, ‖(F.rel s Z k l t).1‖ ≤ A*scRf N} := by
    let C := {p : Config N × Tm | ‖(F.rel s p.1 k l p.2).1‖ ≤ A*scRf N}
    have hC : IsClosed C := isClosed_le (((hp k).sub (hp l)).fst.norm) continuous_const
    have heq : {Z : Config N | ∃ t ∈ Tm, ‖(F.rel s Z k l t).1‖ ≤ A*scRf N} = Prod.fst '' C := by
      ext Z
      constructor
      · rintro ⟨t,ht,he⟩
        exact ⟨(Z,⟨t,ht⟩),he,rfl⟩
      · rintro ⟨⟨Z,t⟩,he,rfl⟩
        exact ⟨t,t.2,he⟩
    rw [heq]
    exact (isClosedMap_fst_of_compactSpace C hC).measurableSet
  simp only [Pred.cgraph,SimpleGraph.fromRel_adj]
  exact MeasurableSet.inter (MeasurableSet.const _) ((he i j).union (he j i))

/-- The canonical-list membership event is measurable. One can partition the
configuration space by the finitely many possible coarse graphs. -/
theorem canon_mem_measurable (F : Pred) {N : ℕ} {s pad Cf cf : ℝ}
    (hF : F.E.Good pad Cf cf) (hs : s ∈ paddedWindow F.E.T pad)
    (ht : Icc F.α F.θ ⊆ paddedWindow F.E.T pad) (A : ℝ) (m : ℕ) (i : Fin N) :
    MeasurableSet {Z : Config N | i ∈ F.canon s Z A m} := by
  classical
  have hg (G : SimpleGraph (Fin N)) :
      MeasurableSet {Z : Config N | F.cgraph s Z A = G} := by
    have hp (u v : Fin N) :
        MeasurableSet {Z : Config N | (F.cgraph s Z A).Adj u v ↔ G.Adj u v} := by
      by_cases h : G.Adj u v
      · simpa only [h,iff_true] using coarse_edge_measurable F hF hs ht A u v
      · rw [show {Z : Config N | (F.cgraph s Z A).Adj u v ↔ G.Adj u v} =
            {Z : Config N | (F.cgraph s Z A).Adj u v}ᶜ by ext Z; simp [h]]
        exact (coarse_edge_measurable F hF hs ht A u v).compl
    have heq : {Z : Config N | F.cgraph s Z A = G} =
        ⋂ u : Fin N, ⋂ v : Fin N, {Z : Config N | (F.cgraph s Z A).Adj u v ↔ G.Adj u v} := by
      ext Z
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun r u v => r ▸ Iff.rfl,fun h => SimpleGraph.ext (funext fun u => funext fun v => propext (h u v))⟩
    rw [heq]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter (hp u)
  let card (G : SimpleGraph (Fin N)) := (Finset.univ.filter fun k => G.Reachable i k).card
  have heq : {Z : Config N | i ∈ F.canon s Z A m} =
      ⋃ G : SimpleGraph (Fin N), ({Z : Config N | F.cgraph s Z A = G} ∩
        {Z : Config N | card G ≤ m ∧ ∀ k : Fin N, G.Reachable i k → ‖(Z k).2‖ ≤ logScale N^2}) := by
    ext Z
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    simp only [Pred.canon,Finset.mem_filter,Finset.mem_univ,true_and,Pred.ccomp]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨G,rfl,h⟩; exact h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun G => (hg G).inter ?_
  change MeasurableSet ({Z : Config N | card G ≤ m} ∩
    {Z : Config N | ∀ k : Fin N, G.Reachable i k → ‖(Z k).2‖ ≤ logScale N^2})
  apply MeasurableSet.inter (MeasurableSet.const _)
  rw [show {Z : Config N | ∀ k : Fin N, G.Reachable i k → ‖(Z k).2‖ ≤ logScale N^2} =
    ⋂ k : Fin N, {Z : Config N | G.Reachable i k → ‖(Z k).2‖ ≤ logScale N^2} by ext Z; simp]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : G.Reachable i k
  · simpa only [hk,true_implies] using
      (measurableSet_le ((continuous_snd.comp (continuous_apply k)).norm.measurable) measurable_const :
        MeasurableSet {Z : Config N | ‖(Z k).2‖ ≤ logScale N^2})
  · simp [hk]

end ChaosF.S7
