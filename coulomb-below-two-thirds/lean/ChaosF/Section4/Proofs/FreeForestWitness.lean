module
public import ChaosF.Section6.Proofs.CoarseGraphCut
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace ChaosF.Proofs
open Finset Set Classical
set_option backward.isDefEq.respectTransparency false

/-- A shortest walk supplies a neighbour one unit closer to the root. -/
theorem free_parent_step {N : ℕ} (G : SimpleGraph (Fin N)) (i root : Fin N)
    (hreach : G.Reachable i root) (hne : i≠root) :
    ∃ j, G.Adj i j ∧ G.dist j root < G.dist i root := by
  obtain ⟨w,hw⟩ := hreach.exists_walk_length_eq_dist
  cases w with
  | nil => exact (hne rfl).elim
  | cons hadj w =>
    exact ⟨_,hadj, (G.dist_le w).trans_lt (by rw [←hw]; simp)⟩

/-- A closed union of large graph components has a parent forest with
at most one root per m+1 vertices. The rank is the distance to the
minimum vertex of its component. -/
theorem free_forest_witness {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (m : ℕ) (hclosed : ∀ i∈S, ∀ j, G.Reachable i j → j∈S)
    (hlarge : ∀ i∈S, m+1 ≤ (coarseGraphComp G i).card) :
    ∃ (p : S → S) (r : S → ℕ),
      (∀ i, p i≠i → G.Adj (p i).val i.val ∧ r (p i)<r i) ∧
      ((univ.filter fun i : S => p i=i).card)*(m+1) ≤ S.card := by
  classical
  let C := coarseGraphComp G
  have hmem (i : Fin N) : i∈C i := (coarseGraphComp_mem G i i).mpr SimpleGraph.Reachable.rfl
  let root := fun i : Fin N => (C i).min' ⟨i,hmem i⟩
  have hroot (i : Fin N) : G.Reachable i (root i) :=
    (coarseGraphComp_mem G _ _).mp (Finset.min'_mem _ _)
  have hCe (i j : Fin N) (h : G.Reachable i j) : C i=C j := by
    ext k
    simp only [C,coarseGraphComp_mem]
    exact ⟨h.symm.trans,h.trans⟩
  have hRe (i j : Fin N) (h : G.Reachable i j) : root i=root j := by
    have hh := hCe i j h
    simp only [root]
    congr 1
  let r := fun i : S => G.dist i.val (root i.val)
  have hP (i : S) : ∃ j : S, (i.val=root i.val ∧ j=i) ∨ (G.Adj j.val i.val ∧ r j<r i) := by
    by_cases hi : i.val=root i.val
    · exact ⟨i,Or.inl ⟨hi,rfl⟩⟩
    · obtain ⟨j,hj,hlt⟩ := free_parent_step G i.val (root i.val) (hroot i.val) hi
      refine ⟨⟨j,hclosed i.val i.property j hj.reachable⟩,Or.inr ⟨hj.symm,?_⟩⟩
      change G.dist j (root j)<G.dist i.val (root i.val)
      rw [←hRe _ _ hj.reachable]
      exact hlt
  choose p hp using hP
  refine ⟨p,r,?_,?_⟩
  · intro i hi
    exact (hp i).resolve_left (fun hh => hi hh.2)
  let R := univ.filter fun i : S => p i=i
  have hfixed (i : S) (hi : p i=i) : i.val=root i.val := by
    rcases hp i with hh|hh
    · exact hh.1
    · rw [hi] at hh
      exact (lt_irrefl _ hh.2).elim
  have hsub (i : S) : C i.val ⊆ S := fun j hj => hclosed i.val i.property j ((coarseGraphComp_mem G _ _).mp hj)
  have hdis (i j : S) (hi : i∈R) (hj : j∈R) (hne : i≠j) : Disjoint (C i.val) (C j.val) := by
    rw [Finset.disjoint_left]
    intro k hki hkj
    have hr := ((coarseGraphComp_mem G _ _).mp hki).trans ((coarseGraphComp_mem G _ _).mp hkj).symm
    have he := hRe _ _ hr
    rw [←hfixed i (mem_filter.mp hi).2,←hfixed j (mem_filter.mp hj).2] at he
    exact hne (Subtype.ext he)
  change R.card*(m+1) ≤ S.card
  calc
    _ = ∑ _i∈R, (m+1) := by simp
    _ ≤ ∑ i ∈ R, (C i.val).card := by
      exact Finset.sum_le_sum (s:=R) (f:=fun _ : S => m+1) (g:=fun i : S => (C i.val).card) (fun i _ => hlarge i.val i.property)
    _ = (R.biUnion fun i => C i.val).card := (card_biUnion (fun i hi j hj hne => hdis i j hi hj hne)).symm
    _ ≤ S.card := card_le_card (fun j hj => by obtain ⟨i,_,hji⟩ := mem_biUnion.mp hj; exact hsub i hji)
end ChaosF.Proofs
