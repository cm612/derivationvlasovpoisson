module
public import ChaosF.Section6.Proofs.CurrentCoarseAdj
public import ChaosF.Section6.Proofs.CurrentSignedEncounter
public import ChaosF.Section6.Proofs.CurrentSignedGate
public import ChaosF.Section6.Proofs.CurrentColourCost
public import ChaosF.Section6.Proofs.CurrentRowCaps

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

def currentVisit {F : Pred} {N : ℕ} (L : Restart N) (Z : Config N) (i j : Fin N) : Prop :=
  ∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a Z i j t).1‖≤7*scRf N

noncomputable def currentVisitEdges {F : Pred} {N : ℕ} (L : Restart N) (Z : Config N) (S : Finset (Fin N)) :
    Finset (Fin N×Fin N) :=
  (S.product S).filter fun a=>a.1<a.2 ∧ currentVisit (F:=F) L Z a.1 a.2

theorem current_visit_symm {F : Pred} {N : ℕ} (L : Restart N) (Z : Config N) (i j : Fin N) :
    currentVisit (F:=F) L Z i j→currentVisit (F:=F) L Z j i := by
  rintro ⟨t,ht,h⟩
  exact ⟨t,ht,by unfold Pred.rel at *; rwa [Prod.fst_sub,norm_sub_rev]⟩

/-- Every edge of the protected list, in either orientation, belongs
to the full hatted receiver list used for the weighted event. -/
theorem current_protected_edge_mem {F : Pred} {N : ℕ} (L : Restart N) (Z : Config N)
    (S : Finset (Fin N)) (A : ℝ) (hA : 20≤A) (m : ℕ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hS : S⊆F.canon L.I.a Z (A+4) m)
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j) (hv : currentVisit (F:=F) L Z i j) :
    (i,j)∈currentRedEdges Z Finset.univ (currentCoarseAdj F (N:=N) L.I.a (A+4))
      (currentEncounter F L (7*scRf N) (logScale N^2) Cf)
      (fun z=>‖z.2‖≤logScale N^2) m := by
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hU : 0<logScale N^2 := pow_pos (zero_lt_one.trans_le (RepulsiveChaos.StepRest.step_logScale_one_le hF.two)) _
  have hi' := (mem_filter.mp (hS hi)).2
  have hj' := (mem_filter.mp (hS hj)).2
  have hscomp (k : Fin N) : k∈F.ccomp L.I.a Z (A+4) k := by
    exact mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl k⟩
  have hvi := hi'.2 i (hscomp i)
  have hvj := hj'.2 j (hscomp j)
  have hAdj : currentCoarseAdj F (N:=N) L.I.a (A+4) (Z i) (Z j) := by
    obtain ⟨t,ht,h⟩ := hv
    refine ⟨t,⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩,?_⟩
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  have hEnc : currentEncounter F L (7*scRf N) (logScale N^2) Cf (Z i) (Z j) := by
    apply currentEncounter_of_visit L _ _ P Bs T pad Cf cf hF Λ hL hh hpad (by positivity) hU _ _ hvi hvj
    obtain ⟨t,ht,h⟩ := hv
    exact ⟨t,⟨ht.1,by linarith [ht.2,hL.len]⟩,h⟩
  exact current_red_edges_cover Z Finset.univ _ _ _ m (i,j) (mem_univ _) (mem_univ _) hij hAdj hEnc hvi hvj
    (current_coarse_canon_degree L.I.a (A+4) Z m i (hS hi)) (current_coarse_canon_degree L.I.a (A+4) Z m j (hS hj))

/-- The protected current visit set has degree at most m in the
retained coarse graph, and the signed weight is exactly zero off it. -/
theorem current_protected_visit_degree {F : Pred} {N : ℕ} (L : Restart N) (Z : Config N)
    (S : Finset (Fin N)) (A : ℝ) (hA : 20≤A) (m : ℕ) (hR : 0<scRf N)
    (Λ : ℝ) (hL : L.Ok F Λ) (hS : S⊆F.canon L.I.a Z (A+4) m) :
    ∀ i∈S,((S.erase i).filter (fun j=>currentVisit (F:=F) L Z i j)).card≤m := by
  intro i hi
  have hsub : (S.erase i).filter (fun j=>currentVisit (F:=F) L Z i j)⊆F.ccomp L.I.a Z (A+4) i := by
    intro j hj
    obtain ⟨hj,hv⟩ := Finset.mem_filter.mp hj
    obtain ⟨t,ht,h⟩ := hv
    have hAdj : (F.cgraph L.I.a Z (A+4)).Adj i j := by
      rw [Pred.cgraph,SimpleGraph.fromRel_adj]
      exact ⟨(Finset.ne_of_mem_erase hj).symm,Or.inl ⟨t,⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩,
        h.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hAdj.reachable⟩
  exact (Finset.card_le_card hsub).trans (mem_filter.mp (hS hi)).2.1

end ChaosF.Proofs
