module

public import RieszChaos.ProofsB.Cut.ChargeDisjoint
public import RieszChaos.ProofsB.Cut.TubeMarked

@[expose] public section
namespace RieszChaos.ProofsB

open Finset Set

variable {N q : ℕ}

abbrev CutChargeTriangle (f : Fin q → CutChargeIndex N) :=
  {a : Fin q // (f a).2.1.val.1 = (f a).2.2.val.1}

abbrev CutChargeLeaves (f : Fin q → CutChargeIndex N) :=
  {a : Fin q // (f a).2.1.val.1 ≠ (f a).2.2.val.1}

abbrev CutChargeEdges (f : Fin q → CutChargeIndex N) :=
  (Fin q × Bool) ⊕ CutChargeLeaves f

def cut_charge_root (a : CutChargeIndex N) : Fin N := a.1.1

def cut_charge_child (f : Fin q → CutChargeIndex N) (a : CutChargeEdges f) : Fin N :=
  match a with
  | .inl (t,false) => (f t).1.2
  | .inl (t,true) => (f t).2.1.val.1
  | .inr t => (f t).2.2.val.1

def cut_charge_parent (f : Fin q → CutChargeIndex N) (a : CutChargeEdges f) : Fin N :=
  match a with
  | .inl (t,false) => cut_charge_root (f t)
  | .inl (t,true) =>
    if (f t).2.1.val.1 = (f t).2.2.val.1 then cut_charge_root (f t)
    else cut_twoVisitMark (f t).1.1 (f t).1.2 (f t).2.1.val.2
  | .inr t => cut_twoVisitMark (f t).1.1 (f t).1.2 (f t).2.2.val.2

def cut_charge_owner (f : Fin q → CutChargeIndex N) (a : CutChargeEdges f) : Fin q :=
  Sum.elim Prod.fst Subtype.val a

def cut_charge_seed (f : Fin q → CutChargeIndex N) : CutChargeTriangle f × Bool ↪ CutChargeEdges f where
  toFun a := .inl (a.1.val,a.2)
  inj' := by
    intro a b h
    have H : (a.1.val,a.2) = (b.1.val,b.2) := Sum.inl.inj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (congrArg (fun t : Fin q × Bool => t.2) H)

theorem cut_charge_index_ne (a : CutChargeIndex N) :
    a.1.1 ≠ a.1.2.val ∧ a.2.1.val.1 ≠ a.1.1 ∧ a.2.1.val.1 ≠ a.1.2.val ∧
      a.2.2.val.1 ≠ a.1.1 ∧ a.2.2.val.1 ≠ a.1.2.val := by
  have h1 := mem_predictionIndexSet.mp (Finset.mem_product.mp a.2.1.property).1
  have h2 := mem_predictionIndexSet.mp (Finset.mem_product.mp
    (Finset.mem_erase.mp a.2.2.property).2).1
  exact ⟨(Finset.mem_filter.mp a.1.2.property).2.ne,h1.1,h1.2,h2.1,h2.2⟩

theorem cut_charge_child_mem (f : Fin q → CutChargeIndex N) (a : CutChargeEdges f) :
    cut_charge_child f a ∈ cut_charge_marks (f (cut_charge_owner f a)) := by
  rcases a with ⟨t,b⟩|t
  · cases b <;> simp [cut_charge_child,cut_charge_owner,cut_charge_marks]
  · simp [cut_charge_child,cut_charge_owner,cut_charge_marks]

theorem cut_charge_child_injective (f : Fin q → CutChargeIndex N)
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j)))) :
    Function.Injective (cut_charge_child f) := by
  intro a b hab
  have howner : cut_charge_owner f a = cut_charge_owner f b := by
    by_contra h
    exact (Finset.disjoint_left.mp (hf h) (cut_charge_child_mem f a))
      (hab ▸ cut_charge_child_mem f b)
  rcases a with ⟨i,bi⟩|i <;> rcases b with ⟨j,bj⟩|j
  · change i = j at howner
    subst j
    cases bi <;> cases bj
    · rfl
    · exact False.elim ((cut_charge_index_ne (f i)).2.2.1 hab.symm)
    · exact False.elim ((cut_charge_index_ne (f i)).2.2.1 hab)
    · rfl
  · change i = j.val at howner
    subst i
    cases bi
    · exact False.elim ((cut_charge_index_ne (f j)).2.2.2.2 hab.symm)
    · exact False.elim (j.property hab)
  · change i.val = j at howner
    subst j
    cases bj
    · exact False.elim ((cut_charge_index_ne (f i)).2.2.2.2 hab)
    · exact False.elim (i.property hab.symm)
  · exact congrArg Sum.inr (Subtype.ext howner)

theorem cut_charge_no_root (f : Fin q → CutChargeIndex N)
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (t : Fin q) (a : CutChargeEdges f) :
    cut_charge_child f a ≠ cut_charge_root (f t) := by
  intro he
  have hm : cut_charge_root (f t) ∈ cut_charge_marks (f t) := by simp [cut_charge_root,cut_charge_marks]
  have ho : cut_charge_owner f a = t := by
    by_contra hn
    exact (Finset.disjoint_left.mp (hf hn) (cut_charge_child_mem f a)) (he ▸ hm)
  subst t
  rcases a with ⟨t,b⟩|t
  · cases b
    · exact (cut_charge_index_ne (f t)).1 he.symm
    · exact (cut_charge_index_ne (f t)).2.1 he
  · exact (cut_charge_index_ne (f t)).2.2.2.1 he

end RieszChaos.ProofsB
