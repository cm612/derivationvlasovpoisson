module
public import RepulsiveChaos.Step.Rest.PriceCandidates

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

abbrev PriceKey (N : ℕ) := EdgeLabel N ⊕ (EdgeLabel N × EdgeLabel N)

def orderedEdge {N : ℕ} (i j : Fin N) : EdgeLabel N := (min i j,max i j)

theorem orderedEdge_of_lt {N : ℕ} (i j : Fin N) (h : i<j) : orderedEdge i j=(i,j) := by
  simp [orderedEdge,min_eq_left h.le,max_eq_right h.le]

theorem orderedEdge_comm {N : ℕ} (i j : Fin N) : orderedEdge i j=orderedEdge j i := by simp [orderedEdge,min_comm,max_comm]

def priceKey {N J : ℕ} : PriceIndex N J → PriceKey N
  | .inl (i,j,_) => .inl (orderedEdge i j)
  | .inr (.inl (i,j,k,_,_)) => .inr (orderedEdge i j,orderedEdge i k)
  | .inr (.inr (i,j,k,l,_,_)) => .inr (orderedEdge i j,orderedEdge k l)

noncomputable def priceKeys {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) : Finset (PriceKey N) :=
  (internalEdges s S).disjSum (((internalEdges s S).product (internalEdges s S)).filter
    (fun p => p.1≠p.2 ∧ edgesInSameComponent s p.1 p.2))

noncomputable def keyWork {N : ℕ} (s : PhysicalStep N) (back : Bool) : PriceKey N → ℝ
  | .inl e => (edgeImpulse s back e)^2/edgeSpeed s back e
  | .inr (e,f) => spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e

theorem priceKeys_sum {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (back : Bool) :
    (∑ k∈priceKeys s S,keyWork s back k) =
      (∑ e∈internalEdges s S,(edgeImpulse s back e)^2/edgeSpeed s back e)+
      ∑ e∈internalEdges s S,∑ f∈(internalEdges s S).filter (fun f => f≠e ∧ edgesInSameComponent s e f),
        spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e := by
  unfold priceKeys
  rw [Finset.sum_disjSum]
  congr 1
  rw [Finset.sum_filter]
  change (∑ a∈(internalEdges s S) ×ˢ (internalEdges s S), _) = _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp [keyWork,ne_comm]

/-- Two distinct ordered edges are either disjoint, or have one common
endpoint. Orient both edges at that endpoint in the latter case. -/
theorem ordered_edges_split {N : ℕ} (e f : EdgeLabel N)
    (he : e.1<e.2) (hf : f.1<f.2) (hne : e≠f) :
    (∃ i j k : Fin N, i≠j ∧ i≠k ∧ j≠k ∧ orderedEdge i j=e ∧ orderedEdge i k=f) ∨
    (e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2) := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨k,l⟩
  dsimp only at he hf ⊢
  by_cases h : i=k
  · subst k
    exact Or.inl ⟨i,j,l,he.ne,hf.ne,fun h => hne (Prod.ext rfl h),
      orderedEdge_of_lt _ _ he,orderedEdge_of_lt _ _ hf⟩
  by_cases h' : i=l
  · subst l
    exact Or.inl ⟨i,j,k,he.ne,hf.ne',fun h => (lt_asymm he (h ▸ hf)),orderedEdge_of_lt _ _ he,
      (orderedEdge_comm _ _).trans (orderedEdge_of_lt _ _ hf)⟩
  by_cases h'' : j=k
  · subst k
    exact Or.inl ⟨j,i,l,he.ne',hf.ne,fun h => (lt_asymm he (h ▸ hf)),
      (orderedEdge_comm _ _).trans (orderedEdge_of_lt _ _ he),orderedEdge_of_lt _ _ hf⟩
  by_cases h''' : j=l
  · subst l
    exact Or.inl ⟨j,i,k,he.ne',hf.ne',h,(orderedEdge_comm _ _).trans (orderedEdge_of_lt _ _ he),
      (orderedEdge_comm _ _).trans (orderedEdge_of_lt _ _ hf)⟩
  exact Or.inr ⟨h,h',h'',h'''⟩

/-- A candidate with a known ordered edge has precisely those two labels. -/
theorem orderedEdge_mem {N : ℕ} (i j : Fin N) (e : EdgeLabel N) (h : orderedEdge i j=e) :
    (i=e.1 ∧ j=e.2) ∨ (i=e.2 ∧ j=e.1) := by
  rcases le_total i j with hij|hji
  · have he : orderedEdge i j=(i,j) := by simp [orderedEdge,min_eq_left hij,max_eq_right hij]
    rw [← h,he];exact Or.inl ⟨rfl,rfl⟩
  · have he : orderedEdge i j=(j,i) := by simp [orderedEdge,min_eq_right hji,max_eq_left hji]
    rw [← h,he];exact Or.inr ⟨rfl,rfl⟩

end RepulsiveChaos.StepRest
