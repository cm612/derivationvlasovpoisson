module

public import RieszChaos.Information.ShortDenseDefs

/-! # Baire selection with increasing accuracies and observation counts -/

@[expose] public section
namespace RieszChaos
open Set

/-- The Baire step on an open set. Both indices are increased, so no
monotonicity assumption on individual finite-observation good sets is
needed. Openness and density are listed separately. -/
theorem dense_baire_selection {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U : Set X} (hU : IsOpen U) (Good : ℕ → ℕ → Set X)
    (hOpen : ∀ j N, IsOpen (Good j N))
    (hSub : ∀ j N, Good j N ⊆ U)
    (hDense : ∀ j, IsDenseSubset (⋃ N > j, Good j N) U) :
    ∃ G : Set X, IsGδ G ∧ IsDenseSubset G U ∧
      ∀ x ∈ G, ∃ j s : ℕ → ℕ, StrictMono j ∧ StrictMono s ∧
        ∀ k, j k < s k ∧ x ∈ Good (j k) (s k) := by
  let V (j : ℕ) : Set X := ⋃ N > j, Good j N
  let G := ⋂ j, V j
  have hVo (j : ℕ) : IsOpen (V j) := isOpen_iUnion fun N => isOpen_iUnion fun _ => hOpen j N
  have hVs (j : ℕ) : V j ⊆ U := by
    intro x hx
    obtain ⟨N,hN⟩ := mem_iUnion.mp hx
    obtain ⟨_,h⟩ := mem_iUnion.mp hN
    exact hSub j N h
  have hGs : G ⊆ U := fun _ hx => hVs 0 (mem_iInter.mp hx 0)
  have himage (A : Set X) (hA : A ⊆ U) :
      ((↑) : U → X) '' (((↑) : U → X) ⁻¹' A) = A := by
    ext x
    exact ⟨fun ⟨u,hu,hux⟩ => hux ▸ hu,fun hx=>⟨⟨x,hA hx⟩,hx,rfl⟩⟩
  letI : BaireSpace U := hU.baireSpace
  have hD (j : ℕ) : Dense (((↑) : U → X) ⁻¹' V j) := by
    apply Subtype.dense_iff.mpr
    rw [himage _ (hVs j)]
    exact (hDense j).2
  have hDG : Dense (((↑) : U → X) ⁻¹' G) := by
    change Dense (((↑) : U → X) ⁻¹' (⋂ j, V j))
    rw [preimage_iInter]
    exact dense_iInter_of_isOpen_nat (fun j=>continuous_subtype_val.isOpen_preimage _ (hVo j)) hD
  refine ⟨G,IsGδ.iInter_of_isOpen hVo,⟨hGs,?_⟩,?_⟩
  · have h := Subtype.dense_iff.mp hDG
    rwa [himage _ hGs] at h
  · intro x hx
    have hNext (j : ℕ) : ∃ N, j<N ∧ x∈Good j N := by
      obtain ⟨N,hN⟩ := mem_iUnion.mp (mem_iInter.mp hx j)
      obtain ⟨hgt,hg⟩ := mem_iUnion.mp hN
      exact ⟨N,hgt,hg⟩
    choose next hn hg using hNext
    let j (k : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ p=>next p+1) k
    let s (k : ℕ) := next (j k)
    have hj : StrictMono j := strictMono_nat_of_lt_succ fun k => by
      change j k<next (j k)+1
      exact (hn (j k)).trans (Nat.lt_succ_self _)
    have hs : StrictMono s := strictMono_nat_of_lt_succ fun k => by
      change next (j k) < next (next (j k)+1)
      exact (Nat.lt_succ_self _).trans (hn _)
    exact ⟨j,s,hj,hs,fun k=>⟨hn _,hg _⟩⟩

end RieszChaos
