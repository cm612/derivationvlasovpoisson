module

public import RieszChaos.ProofsB.SignCore.SgeWeightTrial
public import RieszChaos.ProofsB.SignCore.SgeGraphFloor
public import RieszChaos.ProofsB.SignCore.SgeFloor
public import RieszChaos.ProofsB.S5.Base.S5PersistenceCore

/-! # Positive edges and a uniform lower bound for trial attachments -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter

variable {D : CutTrial} {r N₀ : ℕ} {κ : ℝ}

theorem sge_trial_edge_floor (p : SgmPar D r N₀) (x : SgmX r) (hκ : 0 ≤ κ)
    {i j : Fin r} (hij : i ≠ j) :
    (p.N:ℝ)^(-2:ℝ) ≤ sgmW₀ κ p x s(.inl i,.inl j) := by
  have hne : (Sum.inl i : Fin r ⊕ SgeOther p.blocks) ≠ Sum.inl j := by simpa
  have hi : sgaLeft (p.blocks i) ∈ sgeVertexMarks p.blocks (.inl i) := sgaLeft_mem _
  have hj : sgaLeft (p.blocks j) ∈ sgeVertexMarks p.blocks (.inl j) := sgaLeft_mem _
  have hn : sgaLeft (p.blocks i) ≠ sgaLeft (p.blocks j) := by
    intro he
    exact Finset.disjoint_left.mp (sge_vertexMarks_disjoint p.disj hne) hi (he.symm ▸ hj)
  have ht := continuousOn_predictionMAt_all D.frame.characteristics p.hs D.hT.le
    (signH_le_one' D.row D.hrow p.hN.2) D.row p.N (signB D.row p.N) p.hN.2
    (signB_pos' _ p.hN.2) (sgmZ p x (sgaLeft (p.blocks i))) (sgmZ p x (sgaLeft (p.blocks j)))
  have hf := sge_link_floor D.hrow p.hN.2 hκ D.flow.Φ p.s (sgmZ p x) hn ht
  have h0 := sge_labelWeight_nonneg κ D.row p.hN.2 D.flow.Φ p.s (sgmZ p x)
  rw [sge_contract]
  exact (hf.trans (sge_label_le_collapse h0 hne hi hj)).trans
    (le_mul_of_one_le_left (sge_collapse_nonneg p.blocks h0 _) (by norm_num))

theorem sge_trial_pair_floor (p : SgmPar D r N₀) (x : SgmX r) (hκ : 0 ≤ κ)
    {m : ℕ} (hm : 1 ≤ m) (hu : ∀ F, sgwBlock (sgmW₀ κ p x) m F ≤ 1)
    {i j : Fin r} (hij : i ≠ j) :
    (p.N:ℝ)^(-2:ℝ) ≤ sgmW κ m p {i,j} x :=
  (sge_trial_edge_floor p x hκ hij).trans (sge_hull_pair (sge_contract_nonneg κ p x) hm hu hij)

theorem sge_trial_graph_floor (hr : r ≤ 64) (p : SgmPar D r N₀)
    (x : SgmX r) (hκ : 0 ≤ κ) (hs : κ ≤ predictionKappa)
    {m : ℕ} (hm : 1 ≤ m) (hu : ∀ F, sgwBlock (sgmW₀ κ p x) m F ≤ 1)
    (hc : sgeHullCost (Fin r) ≤ p.N) (i : Fin r) (E : Finset (Fin r)) :
    (p.N:ℝ)^(-500:ℝ) ≤ sgmBeta κ p * sgmW κ m p (insert i E) x := by
  have hn : (1:ℝ) ≤ p.N := by exact_mod_cast p.hN.2
  exact sge_graph_floor hr (fun F => sgwAn_nonneg (sge_contract_nonneg κ p x) m _)
    hu hn hc (sge_beta_bounds D.hrow p.hN.2 hκ hs).1 i
      (fun _ hij => sge_trial_pair_floor p x hκ hm hu hij) E

#print axioms sge_trial_edge_floor
#print axioms sge_trial_pair_floor
#print axioms sge_trial_graph_floor

end RieszChaos.ProofsB
