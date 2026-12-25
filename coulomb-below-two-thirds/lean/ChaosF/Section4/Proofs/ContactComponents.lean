module
public import ChaosF.Section4.Proofs.RegularGraphExceptions

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Contact seeds are the regular labels with a physical edge to the fixed set. -/
noncomputable def contactSeeds {N : ℕ} (I : Step N) (Z : ℝ → Config N) : Finset (Fin N) :=
  univ.filter fun i => i ∉ I.J ∧ ∃ j ∈ I.J, (I.graph Z).Adj i j

theorem contact_regGroup_eq {N : ℕ} (I : Step N) (Z : ℝ → Config N) {i j : Fin N}
    (h : (I.regGraph Z).Reachable i j) : I.regComp Z i = I.regComp Z j :=
  regGraph_eq _ _ _ h

theorem contact_regular_adj {N : ℕ} (I : Step N) (Z : ℝ → Config N) {i j : Fin N}
    (h : (I.graph Z).Adj i j) (hi : i ∉ I.J) (hj : j ∉ I.J) :
    (I.regGraph Z).Adj i j := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  exact ⟨h.ne, Or.inl ⟨hi,hj,h⟩⟩

/-- Enlarge arbitrary deletions by whole small regular components, and
remove the fixed set and every regular component touching it. Large
regular components are already included in the exceptional set. -/
theorem contact_remove_components {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (Ex D : Finset (Fin N)) (m : ℕ)
    (hEx : ∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m) :
    ∃ S : Finset (Fin N),
      Sᶜ.card ≤ I.J.card + Ex.card + m * (Ex.card + D.card + (contactSeeds I Z).card) ∧
      Disjoint S (I.J ∪ Ex ∪ D) ∧
      ∀ i ∈ S, I.comp Z i ⊆ S ∧ I.comp Z i = I.regComp Z i ∧ (I.comp Z i).card ≤ m := by
  classical
  let Bad := Ex ∪ D ∪ contactSeeds I Z
  let Small := Bad.filter fun i => (I.regComp Z i).card ≤ m
  let Loss := Small.biUnion (I.regComp Z)
  let S := (I.J ∪ Ex ∪ Loss)ᶜ
  have hLoss : Loss.card ≤ m * (Ex.card + D.card + (contactSeeds I Z).card) := by
    calc
      _ ≤ ∑ i ∈ Small, (I.regComp Z i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ Small, m := sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ = m * Small.card := by simp [mul_comm]
      _ ≤ m * Bad.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hs (i : Fin N) (hi : i ∈ S) : i ∉ I.J ∧ i ∉ Ex ∧ i ∉ Loss := by
    simpa [S,not_or] using hi
  have hsmall (i : Fin N) (hi : i ∈ S) : (I.regComp Z i).card ≤ m :=
    hEx i (hs i hi).1 (hs i hi).2.1
  have hsafe (i : Fin N) (hi : i ∈ S) (j : Fin N) (hij : (I.regGraph Z).Reachable i j) :
      j ∉ Bad := by
    intro hj
    have he := contact_regGroup_eq I Z hij
    have hjs : (I.regComp Z j).card ≤ m := by rw [← he]; exact hsmall i hi
    exact (hs i hi).2.2 (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hjs⟩,by simpa [Step.regComp] using hij.symm⟩)
  have hsafeJ (i : Fin N) (hi : i ∈ S) (u v : Fin N) (w : (I.graph Z).Walk u v)
      (hu : (I.regGraph Z).Reachable i u) (huJ : u ∉ I.J) :
      (I.regGraph Z).Reachable i v ∧ v ∉ I.J := by
    induction w with
    | nil => exact ⟨hu,huJ⟩
    | @cons u v w huv p ih =>
      have hvJ : v ∉ I.J := by
        intro hv
        have hs' : u ∈ contactSeeds I Z := by
          simp only [contactSeeds,mem_filter,mem_univ,true_and]
          exact ⟨huJ,v,hv,huv⟩
        exact hsafe i hi u hu (mem_union_right _ hs')
      exact ih (hu.trans (contact_regular_adj I Z huv huJ hvJ).reachable) hvJ
  have hcomp (i : Fin N) (hi : i ∈ S) (j : Fin N) (hij : (I.graph Z).Reachable i j) :
      (I.regGraph Z).Reachable i j ∧ j ∉ I.J := by
    obtain ⟨w⟩ := hij
    exact hsafeJ i hi i j w (SimpleGraph.Reachable.refl i) (hs i hi).1
  have hgraph : I.regGraph Z ≤ I.graph Z := by
    intro i j hij
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hij).2 with h | h
    · exact h.2.2
    · exact h.2.2.symm
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [show Sᶜ = I.J ∪ Ex ∪ Loss by simp [S]]
    exact ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)).trans
      (Nat.add_le_add_left hLoss _)
  · rw [Finset.disjoint_left]
    intro i hi hb
    exact hsafe i hi i (SimpleGraph.Reachable.refl i)
      (by rcases mem_union.mp hb with h | h
          · rcases mem_union.mp h with h | h
            · exact ((hs i hi).1 h).elim
            · exact mem_union_left _ (mem_union_left _ h)
          · exact mem_union_left _ (mem_union_right _ h))
  · intro i hi
    have he : I.comp Z i = I.regComp Z i := by
      ext j
      simp only [Step.comp,Step.regComp,mem_filter,mem_univ,true_and]
      exact ⟨fun h => (hcomp i hi j h).1, fun h => SimpleGraph.Reachable.mono hgraph h⟩
    refine ⟨?_,he,by rw [he]; exact hsmall i hi⟩
    intro j hj
    have hj' : (I.graph Z).Reachable i j := by simpa [Step.comp] using hj
    obtain ⟨hjR,hjJ⟩ := hcomp i hi j hj'
    have hjBad := hsafe i hi j hjR
    have hjEx : j ∉ Ex := fun h => hjBad (mem_union_left _ (mem_union_left _ h))
    have hjLoss : j ∉ Loss := by
      intro h
      obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp h
      have hkj' : (I.regGraph Z).Reachable k j := by simpa [Step.regComp] using hkj
      exact hsafe i hi k (hjR.trans hkj'.symm) (mem_filter.mp hk).1
    simp only [S,mem_compl,mem_union,not_or]
    exact ⟨⟨hjJ,hjEx⟩,hjLoss⟩

end ChaosF.Proofs
