module
public import RieszChaos.ProofsB.Mid.MidResidualForceReindex
public import RieszChaos.ProofsB.Mid.MidQuadInjective
public import RieszChaos.ProofsB.Mid.MidN7CovectorKernel
public import RieszChaos.ProofsB.Mid.MidForceSplitRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Four ordered indices and the distinct tuple statistic have
exactly equal multiplicity; no N factor is needed. -/
theorem mid_complement_tuple_sum {N : ℕ} (V : Fin N → Fin N → Fin N → Fin N → ℝ) :
    midTripleSum (fun i j k=>∑ m∈univ \ {i,j,k},V i j k m)=
      ∑ q : Fin 4 → Fin N,if Function.Injective q then V (q 0) (q 1) (q 2) (q 3) else 0 := by
  classical
  let e : (Fin 4 → Fin N) ≃ (Fin N×Fin N×Fin N×Fin N) :=
    { toFun := fun q=>(q 0,q 1,q 2,q 3)
      invFun := fun q=>![q.1,q.2.1,q.2.2.1,q.2.2.2]
      left_inv := by intro q; ext n; fin_cases n <;> rfl
      right_inv := by intro q; rfl }
  have hsum : (∑ q : Fin 4 → Fin N,if Function.Injective q then V (q 0) (q 1) (q 2) (q 3) else 0)=
      ∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ m : Fin N,
        if Function.Injective (![i,j,k,m]:Fin 4 → Fin N) then V i j k m else 0 := by
    calc
      _ = ∑ q : Fin N×Fin N×Fin N×Fin N,
          if Function.Injective (e.symm q) then V q.1 q.2.1 q.2.2.1 q.2.2.2 else 0 := by
        apply Fintype.sum_equiv e
        intro q
        rw [Equiv.symm_apply_apply]
        rfl
      _ = _ := by simp only [Fintype.sum_prod_type]; rfl
  rw [hsum]
  unfold midTripleSum
  refine sum_congr rfl (fun i _=>?_ )
  refine sum_congr rfl (fun j _=>sum_congr rfl (fun k _=>?_))
  by_cases H : i≠j ∧ i≠k ∧ j≠k
  · rw [if_pos H]
    have h (m : Fin N) : Function.Injective (![i,j,k,m]:Fin 4 → Fin N)↔m∉({i,j,k}:Finset (Fin N)) := by
      constructor
      · intro h hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl|rfl
        · exact (by decide : (0:Fin 4)≠3) (h rfl)
        · exact (by decide : (1:Fin 4)≠3) (h rfl)
        · exact (by decide : (2:Fin 4)≠3) (h rfl)
      · intro hm
        have hi : i≠m := fun e=>hm (by simp [e])
        have hj : j≠m := fun e=>hm (by simp [e])
        have hk : j∉({i,k,m}:Finset (Fin N)) := by
          simp only [mem_insert,mem_singleton,not_or]
          exact ⟨H.1.symm,H.2.2,fun e=>hm (by simp [e])⟩
        exact mid_quad_injective i k m j H.2.1 hi (fun e=>hm (by simp [e])) hk
    simp_rw [h]
    rw [←sum_filter]
    congr 1
    ext m
    simp
  · rw [if_neg H]
    symm
    apply sum_eq_zero
    intro m _
    have h : ¬Function.Injective (![i,j,k,m]:Fin 4 → Fin N) := by
      intro hh
      apply H
      refine ⟨?_,?_,?_⟩
      · intro e; exact (by decide : (0:Fin 4)≠1) (hh e)
      · intro e; exact (by decide : (0:Fin 4)≠2) (hh e)
      · intro e; exact (by decide : (1:Fin 4)≠2) (hh e)
    simp [h]
end RieszChaos.ProofsB
