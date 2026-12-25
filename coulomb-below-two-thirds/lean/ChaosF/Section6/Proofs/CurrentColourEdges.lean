module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Select edges using only receiver-colour marks; truncate degree before
conditioning on the independent source colour. -/
noncomputable def currentRedNeighbours {α : Type*} {N : ℕ} (Z : Fin N→α)
    (red : Finset (Fin N)) (adj : α→α→Prop) (i : Fin N) : Finset (Fin N) :=
  red.filter (fun j=>j≠i ∧ adj (Z i) (Z j))

noncomputable def currentRedEdges {α : Type*} {N : ℕ} (Z : Fin N→α)
    (red : Finset (Fin N)) (adj hit : α→α→Prop) (fast : α→Prop) (m : ℕ) : Finset (Fin N×Fin N) :=
  (red.product red).filter fun a=>a.1≠a.2 ∧ adj (Z a.1) (Z a.2) ∧ hit (Z a.1) (Z a.2) ∧
    fast (Z a.1) ∧ fast (Z a.2) ∧
      (currentRedNeighbours Z red adj a.1).card≤ m ∧ (currentRedNeighbours Z red adj a.2).card≤ m

theorem current_red_edges_local {α : Type*} {N : ℕ} (Z Z' : Fin N→α)
    (red : Finset (Fin N)) (adj hit : α→α→Prop) (fast : α→Prop) (m : ℕ)
    (he : ∀ i∈red,Z i=Z' i) :
    currentRedEdges Z red adj hit fast m=currentRedEdges Z' red adj hit fast m := by
  have hN (i : Fin N) (hi : i∈red) : currentRedNeighbours Z red adj i=currentRedNeighbours Z' red adj i := by
    ext j
    simp only [currentRedNeighbours,mem_filter]
    constructor <;> rintro ⟨hj,hne,hj'⟩
    · exact ⟨hj,hne,by rwa [←he i hi,←he j hj]⟩
    · exact ⟨hj,hne,by rwa [he i hi,he j hj]⟩
  ext a
  constructor
  · intro ha
    obtain ⟨hred,h⟩ := Finset.mem_filter.mp ha
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hred
    apply Finset.mem_filter.mpr
    refine ⟨hred,?_⟩
    simpa only [←he _ hi,←he _ hj,←hN _ hi,←hN _ hj] using h
  · intro ha
    obtain ⟨hred,h⟩ := Finset.mem_filter.mp ha
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hred
    apply Finset.mem_filter.mpr
    refine ⟨hred,?_⟩
    simpa only [he _ hi,he _ hj,hN _ hi,hN _ hj] using h

theorem current_red_edges_cover {α : Type*} {N : ℕ} (Z : Fin N→α)
    (red : Finset (Fin N)) (adj hit : α→α→Prop) (fast : α→Prop) (m : ℕ)
    (a : Fin N×Fin N) (hi : a.1∈red) (hj : a.2∈red) (hij : a.1≠a.2)
    (hA : adj (Z a.1) (Z a.2)) (hH : hit (Z a.1) (Z a.2))
    (hf : fast (Z a.1)) (hf' : fast (Z a.2))
    (hfull : (currentRedNeighbours Z Finset.univ adj a.1).card≤ m)
    (hfull' : (currentRedNeighbours Z Finset.univ adj a.2).card≤ m) :
    a∈currentRedEdges Z red adj hit fast m := by
  have hle (i : Fin N) : (currentRedNeighbours Z red adj i).card≤(currentRedNeighbours Z Finset.univ adj i).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij,hA,hH,hf,hf',(hle _).trans hfull,(hle _).trans hfull'⟩

theorem current_red_edges_incidence {α : Type*} {N : ℕ} (Z : Fin N→α)
    (red : Finset (Fin N)) (adj hit : α→α→Prop) (fast : α→Prop) (m : ℕ)
    (hsym : ∀ x y,adj x y→adj y x) (i : Fin N) :
    ((currentRedEdges Z red adj hit fast m).filter (fun a=>i∈({a.1,a.2} : Finset (Fin N)))).card≤2*m := by
  let E := currentRedEdges Z red adj hit fast m
  let L := E.filter (fun a=>a.1=i)
  let R := E.filter (fun a=>a.2=i)
  have hL : L.card≤ m := by
    by_cases hn : L.Nonempty
    swap; simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨a,ha⟩ := hn
    have hm : (currentRedNeighbours Z red adj i).card≤ m := by
      obtain ⟨hE,he⟩ := mem_filter.mp ha
      obtain ⟨_,_,_,_,_,hd,_⟩ := (mem_filter.mp hE).2
      exact he ▸ hd
    have hsub : L.image Prod.snd⊆currentRedNeighbours Z red adj i := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      obtain ⟨he',h1⟩ := mem_filter.mp he
      obtain ⟨hred,hne,hadj,_,_,_,_,_⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨(mem_product.mp hred).2,by rw [←h1]; exact hne.symm,by rw [←h1]; exact hadj⟩
    have heq : (L.image Prod.snd).card=L.card := card_image_of_injOn (fun a ha b hb h=>Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h)
    exact (by rw [←heq]; exact card_le_card hsub : L.card≤_).trans hm
  have hR : R.card≤ m := by
    by_cases hn : R.Nonempty
    swap; simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨a,ha⟩ := hn
    have hm : (currentRedNeighbours Z red adj i).card≤ m := by
      obtain ⟨hE,he⟩ := mem_filter.mp ha
      obtain ⟨_,_,_,_,_,_,hd⟩ := (mem_filter.mp hE).2
      exact he ▸ hd
    have hsub : R.image Prod.fst⊆currentRedNeighbours Z red adj i := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      obtain ⟨he',h1⟩ := mem_filter.mp he
      obtain ⟨hred,hne,hadj,_,_,_,_,_⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨(mem_product.mp hred).1,by rw [←h1]; exact hne,by rw [←h1]; exact hsym _ _ hadj⟩
    have heq : (R.image Prod.fst).card=R.card := card_image_of_injOn (fun a ha b hb h=>Prod.ext h
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    exact (by rw [←heq]; exact card_le_card hsub : R.card≤_).trans hm
  have hsub : E.filter (fun a=>i∈({a.1,a.2} : Finset (Fin N)))⊆ L∪R := by
    intro a ha
    obtain ⟨he,hi⟩ := mem_filter.mp ha
    have hi' : i=a.1 ∨ i=a.2 := by simpa [] using hi
    rcases hi' with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,h.symm⟩)
  exact (Finset.card_le_card hsub).trans ((card_union_le L R).trans (by omega))

end ChaosF.Proofs
