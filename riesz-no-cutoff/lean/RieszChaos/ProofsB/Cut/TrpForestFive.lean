module

public import RieszChaos.ProofsB.Cut.TrpForestOrder

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

private theorem cut_triple_branch {N : ℕ} (a : CutTripleIndex N) (r : Fin N)
    (hr : r ∈ ({a.i,a.j,a.k} : Finset (Fin N))) :
    ∃ (x y : Fin N) (q f : Bool),
      ({r,x,y} : Finset (Fin N)) = {a.i,a.j,a.k} ∧
      r ≠ x ∧ r ≠ y ∧ x ≠ y ∧
      (if f then ({x,r} : Finset (Fin N)) else {y, if q then x else r}) = {a.i,a.j} ∧
      (if f then ({y,if q then x else r} : Finset (Fin N)) else {x,r}) = {a.i,a.k} := by
  obtain ⟨hki,hkj⟩ := mem_predictionIndexSet.mp a.hk
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨a.j,a.k,false,true,rfl,a.hij,hki.symm,hkj.symm,pair_comm _ _,pair_comm _ _⟩
  · refine ⟨a.i,a.k,true,true,?_,a.hij.symm,hkj.symm,hki.symm,rfl,pair_comm _ _⟩
    rw [insert_comm]
  · refine ⟨a.i,a.j,true,false,?_,hki,hkj,a.hij,pair_comm _ _,rfl⟩
    rw [insert_comm a.k a.i, pair_comm a.k a.j]

set_option maxHeartbeats 650000 in
/-- The four indexed edges match the two predictions and then the two switches. -/
theorem cut_triple_five_forest {N : ℕ} (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 5) :
    ∃ (T : CutForest (N := N) (Fin 4) 4) (e : Fin 4 → Fin 4),
      Function.Injective e ∧
      cut_triple_edge T (e 0) a.i a.j ∧ cut_triple_edge T (e 1) b.i b.j ∧
      cut_triple_edge T (e 2) a.i a.k ∧ cut_triple_edge T (e 3) b.i b.k := by
  let A : Finset (Fin N) := {a.i,a.j,a.k}
  let B : Finset (Fin N) := {b.i,b.j,b.k}
  have hcard (c : CutTripleIndex N) : ({c.i,c.j,c.k} : Finset (Fin N)).card = 3 := by
    obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp c.hk
    simp [c.hij,hi.symm,hj.symm]
  have hU : (A ∪ B).card = 5 := (congrArg card (cut_triple_labels_union a b)).symm.trans hc
  have hI := card_union_add_card_inter A B
  rw [hU, show A.card = 3 from hcard a, show B.card = 3 from hcard b] at hI
  obtain ⟨r,hr⟩ := card_eq_one.mp (show (A ∩ B).card = 1 by omega)
  have hrA : r ∈ A := (mem_inter.mp (show r ∈ A ∩ B by rw [hr]; simp)).1
  have hrB : r ∈ B := (mem_inter.mp (show r ∈ A ∩ B by rw [hr]; simp)).2
  obtain ⟨x,y,q,f,ha,hrx,hry,hxy,hap,has⟩ := cut_triple_branch a r hrA
  obtain ⟨z,w,k,g,hb,hrz,hrw,hzw,hbp,hbs⟩ := cut_triple_branch b r hrB
  have noCross (l l' : Fin N) (hl : l ∈ ({x,y} : Finset (Fin N)))
      (hl' : l' ∈ ({z,w} : Finset (Fin N))) (hne : l ≠ r) : l ≠ l' := by
    intro he
    have h₁ : l ∈ A := by
      change l ∈ ({a.i,a.j,a.k} : Finset (Fin N))
      rw [← ha]; exact mem_insert_of_mem hl
    have h₂ : l ∈ B := by
      change l ∈ ({b.i,b.j,b.k} : Finset (Fin N))
      rw [← hb,he]; exact mem_insert_of_mem hl'
    exact hne (mem_singleton.mp (hr ▸ mem_inter.mpr ⟨h₁,h₂⟩))
  have hxz := noCross x z (by simp) (by simp) hrx.symm
  have hxw := noCross x w (by simp) (by simp) hrx.symm
  have hyz := noCross y z (by simp) (by simp) hry.symm
  have hyw := noCross y w (by simp) (by simp) hry.symm
  let V : Fin 5 → Fin N := ![r,x,y,z,w]
  have hV : Function.Injective V := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [V, hrx, hrx.symm, hry, hry.symm, hrz, hrz.symm, hrw, hrw.symm,
        hxy,hxy.symm,hxz,hxz.symm,hxw,hxw.symm,hyz,hyz.symm,hyw,hyw.symm,hzw,hzw.symm] at hij ⊢
  let P : Fin 4 → Fin 5 := ![0,if q then 1 else 0,0,if k then 3 else 0]
  have hP (e : Fin 4) : (P e).val < e.val + 1 := by
    fin_cases e <;> cases q <;> cases k <;> decide +revert
  let T := cut_triple_ordered_forest V hV P hP
  have h0 : cut_triple_edge T 0 x r := cut_triple_ordered_edge V hV P hP 0
  have h1 : cut_triple_edge T 1 y (if q then x else r) := by
    cases q <;> exact cut_triple_ordered_edge V hV P hP 1
  have h2 : cut_triple_edge T 2 z r := cut_triple_ordered_edge V hV P hP 2
  have h3 : cut_triple_edge T 3 w (if k then z else r) := by
    cases k <;> exact cut_triple_ordered_edge V hV P hP 3
  let e : Fin 4 → Fin 4 := ![if f then 0 else 1,if g then 2 else 3,
    if f then 1 else 0,if g then 3 else 2]
  refine ⟨T,e,?_,?_,?_,?_,?_⟩
  · cases f <;> cases g <;> decide +revert
  · cases f
    · exact h1.trans hap
    · exact h0.trans hap
  · cases g
    · exact h3.trans hbp
    · exact h2.trans hbp
  · cases f
    · exact h0.trans has
    · exact h1.trans has
  · cases g
    · exact h2.trans hbs
    · exact h3.trans hbs

end RieszChaos.ProofsB
