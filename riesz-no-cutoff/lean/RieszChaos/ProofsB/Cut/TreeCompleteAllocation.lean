module

public import RieszChaos.ProofsB.Cut.TreeRemap
public import RieszChaos.ProofsB.Cut.TreeSeedDistinct

@[expose] public section
namespace RieszChaos.ProofsB
open SimpleGraph Filter Finset
open scoped Sym2

set_option maxHeartbeats 750000 in
/-- The selected seeds, remaining predictions, and visits partition an
actual chart. Unused occurrences pay the deterministic duration bound. -/
theorem cut_tree_complete_allocation {N m : ℕ} {O : Type} [Fintype O]
    (B : O → CutTreeBlock N) [Fintype (cut_tree_active_marks B)]
    (hB : ∀ a, ∃ b, a ≠ b ∧
      (cut_tree_block_graph (fun a => cut_tree_block_marks (B a))).Reachable a b)
    (hm : Fintype.card (cut_tree_active_marks B) ≤ m) :
    ∃ (P S W E : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype W) (_ : Fintype E)
      (F : CutForest (N := N) (P ⊕ (S ⊕ W)) m),
      Nonempty (CutTreeAllocation (E := E) B F) ∧
      ∃ c : ℕ, 2*c ≤ Fintype.card P ∧
        Fintype.card (cut_tree_active_marks B) =
          c+Fintype.card S+Fintype.card P+Fintype.card S+Fintype.card W := by
  classical
  let G := cut_tree_block_graph (fun a => cut_tree_block_marks (B a))
  obtain ⟨a,b,hseed,κ,_,T,hcount,hret,hsupport⟩ := cut_tree_sample_forest B hB
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let edge := cut_tree_chart_edges T
  let pred := fun o => cut_tree_pred_pair (B o)
  let rep := fun c : G.ConnectedComponent => pred (a c) = pred (b c)
  let S := {c // rep c}
  let U := {c // ¬rep c}
  let t₁ := fun c => ((hret c).1).choose
  let t₂ := fun c => ((hret c).2).choose
  have ht₁ (c) : edge (t₁ c) = pred (a c) := ((hret c).1).choose_spec
  have ht₂ (c) : edge (t₂ c) = pred (b c) := ((hret c).2).choose_spec
  have hsame {o o'} (h : pred o = pred o') :
      G.connectedComponentMk o = G.connectedComponentMk o' := cut_tree_pred_component B h
  have hrep_pair (c : S) : pred (a c) = pred (b c) := c.property
  let tS : S ↪ κ :=
    ⟨fun c => t₁ c.val,fun c c' h => by
      have he := hsame ((ht₁ c).symm.trans ((congrArg edge h).trans (ht₁ c')))
      exact Subtype.ext ((hseed c).1.symm.trans (he.trans (hseed c').1))⟩
  let Visit := {o : O // (B o).k.isSome}
  let v : Visit → Fin N := fun o => (B o).k.get o.property
  have hv (o : Visit) : (B o).k = some (v o) := (Option.some_get _).symm
  let visit := fun o : Visit => cut_tree_visit_pair (B o) (v o)
  let seed := fun t : κ => if h : ∃ c : S, tS c = t then some (a h.choose.val) else none
  have hsseed (t o) (ho : seed t = some o) : pred o = edge t := by
    unfold seed at ho
    split at ho
    · rename_i h
      have he := Option.some.inj ho
      exact (congrArg pred he).symm.trans ((ht₁ _).symm.trans (congrArg edge h.choose_spec))
    · simp at ho
  have hst (c : S) : seed (tS c) = some (a c) := by
    have h : ∃ c' : S, tS c' = tS c := ⟨c,rfl⟩
    unfold seed
    rw [dite_eq_left h,tS.injective h.choose_spec]
  have hsup (t : κ) : (∃ o, pred o = edge t) ∨ ∃ o : Visit, visit o = edge t := by
    rcases hsupport t with ⟨o,ho⟩|⟨o,k,hk,he⟩
    · exact Or.inl ⟨o,ho.symm⟩
    · have ho : (B o).k.isSome := by simp [hk]
      let w : Visit := ⟨o,ho⟩
      have heq : v w = k := Option.some.inj ((hv w).symm.trans hk)
      exact Or.inr ⟨w,by dsimp [visit]; rw [heq]; exact he.symm⟩
  obtain ⟨f,hf,hfs,hfp⟩ := cut_tree_edge_choose edge pred visit seed hsseed hsup
  have hfS (c : S) : f (tS c) = .inl (a c) := hfs _ _ (hst c)
  obtain ⟨P,W,_,_,e,heS,heP,heW⟩ := cut_tree_remap_types tS f
    (fun c => ⟨a c,hfS c⟩)
  let F := cut_tree_remap T e hm
  choose p hp using heP
  choose w hw using heW
  let full : P ↪ O := ⟨p,fun x y h => e.injective (f.injective ((hp x).trans
    ((congrArg Sum.inl h).trans (hp y).symm))) |> Sum.inl.inj⟩
  let get := fun (t : S × Bool) => if t.2 then a t.1 else b t.1
  have hget (t : S × Bool) : G.connectedComponentMk (get t) = t.1.val := by
    cases h : t.2 <;> simp only [get,h,Bool.false_eq_true,ite_true,ite_false]
    · exact (hseed _).2.1
    · exact (hseed _).1
  have hgetedge (t : S × Bool) : pred (get t) = edge (tS t.1) := by
    cases h : t.2 <;> simp only [get,h,Bool.false_eq_true,ite_true,ite_false]
    · exact (hrep_pair t.1).symm.trans (ht₁ _).symm
    · exact (ht₁ _).symm
  have hgetinj : Function.Injective get := by
    rintro ⟨x,v⟩ ⟨y,w⟩ he'
    have heC : x = y := Subtype.ext ((hget (x,v)).symm.trans
      ((congrArg G.connectedComponentMk he').trans (hget (y,w))))
    subst y
    have hb : v = w := by
      cases v <;> cases w <;> first | rfl | exact False.elim ((hseed x).2.2.1 he') |
        exact False.elim ((hseed x).2.2.1 he'.symm)
    exact Prod.ext rfl hb
  let repO : S × Bool ↪ O := ⟨get,hgetinj⟩
  let visitO : W ↪ O :=
    ⟨fun a => (w a).val,fun a b he' => Sum.inr.inj (Sum.inr.inj (e.injective (f.injective ((hw a).trans
      ((congrArg Sum.inr (Subtype.ext he')).trans (hw b).symm)))))⟩
  have hfull (t : P) : edge (e (.inl t)) = pred (full t) := by
    rw [← hf, hp]
    rfl
  have hd : Disjoint (Set.range full) (Set.range repO) := by
    rw [Set.disjoint_left]
    rintro o ⟨p,rfl⟩ ⟨s,hs⟩
    have he' : e (.inl p) = e (.inr (.inl s.1)) :=
      edge.injective ((hfull p).trans ((congrArg pred hs).symm.trans
        ((hgetedge s).trans (congrArg edge (heS s.1)).symm)))
    exact Sum.inl_ne_inr (e.injective he')
  obtain ⟨E,_,hAlloc⟩ := cut_tree_allocate B F full repO visitO hd
    (fun t => hfull t) (fun t b => by
      rw [cut_tree_remap_edge,heS]
      exact (hgetedge (t,b)).symm)
    (fun t => by
      refine ⟨v (w t),hv _,?_⟩
      rw [cut_tree_remap_edge,← hf,hw]
      rfl)
  let tU := fun (c : U × Bool) => if c.2 then t₁ c.1 else t₂ c.1
  let oU := fun (c : U × Bool) => if c.2 then a c.1 else b c.1
  have htU (t : U × Bool) : edge (tU t) = pred (oU t) := by
    cases h : t.2 <;> simp only [tU,oU,h,Bool.false_eq_true,ite_true,ite_false]
    · exact ht₂ _
    · exact ht₁ _
  have hoU (t : U × Bool) : G.connectedComponentMk (oU t) = t.1.val := by
    cases h : t.2 <;> simp only [oU,h,Bool.false_eq_true,ite_true,ite_false]
    · exact (hseed _).2.1
    · exact (hseed _).1
  have htUinj : Function.Injective tU := by
    rintro ⟨x,v⟩ ⟨y,w⟩ he'
    have hp' := (htU (x,v)).symm.trans ((congrArg edge he').trans (htU (y,w)))
    have hC := (hoU (x,v)).symm.trans ((hsame hp').trans (hoU (y,w)))
    have hxy : x = y := Subtype.ext hC
    subst y
    have hb : v = w := by
      cases v <;> cases w <;> first | rfl | exact False.elim (x.property hp') |
        exact False.elim (x.property hp'.symm)
    exact Prod.ext rfl hb
  have htU_mem (x : U × Bool) : ∃ p : P, e (.inl p) = tU x := by
    cases h : e.symm (tU x) with
    | inl p => exact ⟨p,by rw [← h,e.apply_symm_apply]⟩
    | inr t =>
      have he' : e (.inr t) = tU x := by rw [← h,e.apply_symm_apply]
      rcases t with c|tV
      · have hp' := (htU x).symm.trans ((congrArg edge (he'.symm.trans (heS c))).trans (ht₁ c))
        have hC := (hoU x).symm.trans ((hsame hp').trans (hseed c).1)
        exact False.elim (x.1.property (hC ▸ c.property))
      · obtain ⟨o,ho⟩ := hfp (tU x) ⟨oU x,(htU x).symm⟩
        have hbad : f (tU x) = .inr (w tV) := by rw [← he',hw]
        rw [ho] at hbad
        cases hbad
  choose toP htoP using htU_mem
  have hple : Fintype.card U * 2 ≤ Fintype.card P := by
    simpa using Fintype.card_le_of_injective toP (fun x y h =>
      htUinj ((htoP x).symm.trans ((congrArg (fun a => e (.inl a)) h).trans (htoP y))))
  change Nat.card κ + Nat.card G.ConnectedComponent = Fintype.card (cut_tree_active_marks B) at hcount
  have hcomp : Fintype.card S + Fintype.card U = Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl rep)
  have hk : Fintype.card P + Fintype.card S + Fintype.card W = Nat.card κ := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_congr e]
    simp [Nat.add_assoc]
  exact ⟨P,S,W,E,inferInstance,inferInstance,inferInstance,inferInstance,F,hAlloc,
    Fintype.card U,by simpa [Nat.mul_comm] using hple,by omega⟩

end RieszChaos.ProofsB
