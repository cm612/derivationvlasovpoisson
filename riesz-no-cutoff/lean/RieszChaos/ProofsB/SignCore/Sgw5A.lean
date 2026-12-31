module

public import RieszChaos.ProofsB.SignCore.SgwDefs

/-! # Generic finite lemmas for the hull and forest bounds (prefix `sgw5`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

theorem sgw5_prod_union_le {β : Type*} [DecidableEq β] (ω : β → ℝ) (h0 : ∀ e, 0 ≤ ω e) (h1 : ∀ e, ω e ≤ 1)
    (A B : Finset β) : (∏ e ∈ A, ω e) * (∏ e ∈ B, ω e) ≤ ∏ e ∈ A ∪ B, ω e := by
  have hI : ∏ e ∈ A ∩ B, ω e ≤ 1 := Finset.prod_le_one₀ (fun e _ => h0 e) (fun e _ => h1 e)
  have hU : 0 ≤ ∏ e ∈ A ∪ B, ω e := Finset.prod_nonneg fun e _ => h0 e
  rw [← Finset.prod_union_inter]
  exact mul_le_of_le_one_right hU hI

theorem sgw5_prod_biUnion_le {ι' β : Type*} [DecidableEq ι'] [DecidableEq β] (ω : β → ℝ)
    (h0 : ∀ e, 0 ≤ ω e) (h1 : ∀ e, ω e ≤ 1) (s : Finset ι') (g : ι' → Finset β) :
    ∏ F ∈ s, ∏ e ∈ g F, ω e ≤ ∏ e ∈ s.biUnion g, ω e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert F s hF ih =>
    rw [Finset.prod_insert hF, Finset.biUnion_insert]
    have hA : 0 ≤ ∏ e ∈ g F, ω e := Finset.prod_nonneg fun e _ => h0 e
    exact (mul_le_mul_of_nonneg_left ih hA).trans (sgw5_prod_union_le ω h0 h1 _ _)

theorem sgw5_expand {ι' β : Type*} [Fintype ι'] [DecidableEq ι'] [DecidableEq β] (ω : β → ℝ)
    (s : Finset ι') (t : ι' → Finset (Finset β)) (w : ι' → ℝ)
    (hw : ∀ F ∈ s, w F = ∑ G ∈ t F, ∏ e ∈ G, ω e) :
    ∏ F ∈ s, w F = ∑ g ∈ Fintype.piFinset (fun F => if F ∈ s then t F else {∅}),
      ∏ F, ∏ e ∈ g F, ω e := by
  have h1 : ∀ F, (if F ∈ s then w F else 1) =
      ∑ G ∈ (if F ∈ s then t F else {∅}), ∏ e ∈ G, ω e := by
    intro F
    by_cases hF : F ∈ s
    · rw [if_pos hF, if_pos hF]; exact hw F hF
    · simp [hF]
  have h2 : ∏ F ∈ s, w F = ∏ F, (if F ∈ s then w F else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h2, Finset.prod_congr rfl fun F _ => h1 F]
  exact Finset.prod_univ_sum (fun F => if F ∈ s then t F else {∅}) (fun F G => ∏ e ∈ G, ω e)

theorem sgw5_mem_verts {V : Type*} [Fintype V] (G : Finset (Sym2 V)) (v : V) :
    v ∈ sgwVerts G ↔ ∃ e ∈ G, v ∈ e := by
  simp [sgwVerts]

theorem sgw5_join_mono {V : Type*} (G H : Finset (Sym2 V)) (h : G ⊆ H) {a b : V}
    (hab : SgwJoin G a b) : SgwJoin H a b := by
  unfold SgwJoin at *
  exact SimpleGraph.Reachable.mono' (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 h)) a b hab

theorem sgw5_join_trans {V : Type*} {G : Finset (Sym2 V)} {a b c : V} (h1 : SgwJoin G a b)
    (h2 : SgwJoin G b c) : SgwJoin G a c := by
  unfold SgwJoin at *
  exact h1.trans h2

theorem sgw5_join_symm {V : Type*} {G : Finset (Sym2 V)} {a b : V} (h1 : SgwJoin G a b) :
    SgwJoin G b a := by
  unfold SgwJoin at *
  exact h1.symm

theorem sgw5_join_refl {V : Type*} (G : Finset (Sym2 V)) (a : V) : SgwJoin G a a := by
  unfold SgwJoin
  exact SimpleGraph.Reachable.refl a

/-- The admissible edge sets for a block `F` (one-element blocks carry the empty set). -/
noncomputable def sgw5T {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] (m : ℕ)
    (F : Finset ι) : Finset (Finset (Sym2 (ι ⊕ L))) :=
  if F.card ≤ 1 then {∅} else
    Finset.univ.filter fun G => G.card ≤ m ∧ SgwConn G ∧ F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts G

theorem sgw5_block_eq {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] (ω : Sym2 (ι ⊕ L) → ℝ)
    (m : ℕ) (F : Finset ι) : sgwBlock ω m F = ∑ G ∈ sgw5T m F, ∏ e ∈ G, ω e := by
  unfold sgwBlock sgwAn sgw5T
  by_cases h : F.card ≤ 1
  · have h' : (F.map (Function.Embedding.inl : ι ↪ ι ⊕ L)).card ≤ 1 := by rw [Finset.card_map]; exact h
    rw [if_pos h', if_pos h, Finset.sum_singleton, Finset.prod_empty]
  · have h' : ¬ (F.map (Function.Embedding.inl : ι ↪ ι ⊕ L)).card ≤ 1 := by rw [Finset.card_map]; exact h
    rw [if_neg h', if_neg h, Finset.sum_filter]
    convert rfl

theorem sgw5_card_biUnion {ι' β : Type*} [Fintype ι'] [DecidableEq β] (m : ℕ) (g : ι' → Finset β)
    (hg : ∀ F, (g F).card ≤ m) : (Finset.univ.biUnion g).card ≤ Fintype.card ι' * m := by
  calc (Finset.univ.biUnion g).card ≤ ∑ F ∈ Finset.univ, (g F).card := Finset.card_biUnion_le
    _ ≤ ∑ F ∈ (Finset.univ : Finset ι'), m := Finset.sum_le_sum fun F _ => hg F
    _ = Fintype.card ι' * m := by simp [mul_comm]

end RieszChaos.ProofsB
