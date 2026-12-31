module

public import RieszChaos.ProofsB.SignCore.SgeWeightDouble
public import RieszChaos.ProofsB.SignCore.SgmInputs

/-! # The trial's symmetrised links give twice the contracted label weights -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter

variable {D : CutTrial} {r N₀ : ℕ}

theorem sge_pts_eq (p : SgmPar D r N₀) (a : Fin r ⊕ SgtOut (sgmLam p)) :
    sgtPts (sgmLam p) a = sgeVertexMarks p.blocks a := by cases a <;> rfl

theorem sge_contract (κ : ℝ) (p : SgmPar D r N₀) (x : SgmX r) :
    sgmW₀ κ p x = fun e => 2 * sgeBlockWeight κ D.row p.N D.flow.Φ p.s (sgmZ p x) p.blocks e := by
  funext e
  induction e using Sym2.ind with
  | _ a b =>
    unfold sgeBlockWeight
    refine Eq.trans ?_ (congrArg (fun z : ℝ => 2 * z)
      (sge_collapse_apply p.blocks (sgeLabelWeight κ D.row p.N D.flow.Φ p.s (sgmZ p x)) a b)).symm
    by_cases h : a = b
    · subst b
      simp [sgmW₀, sgtW]
      exact fun h => (h rfl).elim
    simp only [sgmW₀, sgtW, Sym2.lift_mk, h, ↓reduceIte,
      sge_pts_eq]
    split
    · rename_i he
      exact (h he).elim
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := by
      intro he
      exact Finset.disjoint_left.mp (sge_vertexMarks_disjoint p.disj h) hi (he.symm ▸ hj)
    rw [sge_labelWeight_apply, ite_eq_right hij]
    change (p.N : ℝ) ^ κ * (G.linkWeight D.row p.N D.flow.Φ p.s (sgmZ p x) i j + G.linkWeight D.row p.N D.flow.Φ p.s (sgmZ p x) j i) = _
    rw [sge_linkWeight_comm _ _ _ _ _ j i]
    ring

theorem sge_contract_nonneg (κ : ℝ) (p : SgmPar D r N₀) (x : SgmX r) :
    ∀ e, 0 ≤ sgmW₀ κ p x e := by
  rw [sge_contract]
  exact fun e => mul_nonneg (by norm_num) (sge_collapse_nonneg p.blocks
    (sge_labelWeight_nonneg κ D.row p.hN.2 D.flow.Φ p.s (sgmZ p x)) e)

theorem sge_contract_good (D : CutTrial) {κ : ℝ} (hκ : 0 < κ)
    (hsmall : κ ≤ predictionKappa / 4) :
    ∀ᶠ N₀ : ℕ in atTop, ∀ {r : ℕ} (p : SgmPar D r N₀) (x : SgmX r),
      sgmZ p x ∈ cut_chart_good D p.s p.N →
        SgwEdge (sgmW₀ κ p x) ((p.N : ℝ) ^ (-κ)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (sge_block_edge_double (flow := D.flow) (χ := D.χ) D.hrow hκ hsmall)
  filter_upwards [eventually_ge_atTop n] with N₀ hN₀ r p x hx
  rw [sge_contract]
  exact hn p.N (hN₀.trans p.hN.1) p.s (sgmZ p x) hx p.disj

#print axioms sge_pts_eq
#print axioms sge_contract
#print axioms sge_contract_nonneg
#print axioms sge_contract_good
end RieszChaos.ProofsB
