module
public import RieszChaos.ProofsB.Mid.MidN8ForceSplitTriple
public import RieszChaos.ProofsB.Mid.MidSumMultiplicity
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Reindex a distinct-four-label conditional force from the shifted
pair grouping (i,j,k; extra m) to the N6/N7 grouping (i,j,m; shift k). -/
theorem mid_force_reindex {N : ℕ} (V : Fin N→Fin N→Fin N→Fin N→ℝ) :
    midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},V i j k m)=
      midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},V i j k m) := by
  classical
  have hstep (i j k : Fin N) :
      (if i≠j ∧ i≠k ∧ j≠k then ∑ m∈univ \ {i,j,k},V i j k m else 0) =
      ∑ m : Fin N, if (i≠j ∧ i≠k ∧ j≠k) ∧ m∉({i,j,k}:Finset (Fin N)) then V i j k m else 0 := by
    by_cases H : i≠j ∧ i≠k ∧ j≠k
    · simp only [if_pos H,true_and]
      rw [←sum_filter]
      congr 1
      ext m
      simp [H]
    · simp [H]
  have hstep' (i j m : Fin N) :
      (if i≠j ∧ i≠m ∧ j≠m then ∑ k∈univ \ {i,j,m},V i j k m else 0) =
      ∑ k : Fin N, if (i≠j ∧ i≠m ∧ j≠m) ∧ k∉({i,j,m}:Finset (Fin N)) then V i j k m else 0 := by
    by_cases H : i≠j ∧ i≠m ∧ j≠m
    · simp only [if_pos H,true_and]
      rw [←sum_filter]
      congr 1
      ext k
      simp [H]
    · simp [H]
  unfold midTripleSum
  simp_rw [hstep,hstep']
  refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>?_))
  rw [sum_comm]
  refine sum_congr rfl (fun m _=>sum_congr rfl (fun k _=>?_))
  congr 1
  simp only [mem_insert,mem_singleton,not_or]
  grind
end RieszChaos.ProofsB
