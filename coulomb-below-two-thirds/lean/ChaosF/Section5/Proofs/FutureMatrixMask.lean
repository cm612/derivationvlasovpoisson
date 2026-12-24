module
public import ChaosF.Section5.Proofs.FutureMatrixTupleTest

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- The visit endpoints are in S while both matrix endpoints may still
be in the larger frozen source list S₀. -/
noncomputable def futureMasked {N : ℕ} (S : Finset (Fin N)) (K : Fin N→Fin N→ℝ) (i j : Fin N) : ℝ :=
  if i∈S ∧ j∈S ∧ i≠j then K i j else 0

theorem future_masked_facts {N : ℕ} (S : Finset (Fin N)) (K : Fin N→Fin N→ℝ)
    (hK : ∀ i j,0≤K i j) (hKs : ∀ i j,K i j=K j i) (C : ℝ) (hC : 0≤C)
    (hrow : ∀ i∈S,∑ j∈S.erase i,K i j≤C) :
    (∀ i j,0≤futureMasked S K i j) ∧ (∀ i j,futureMasked S K i j=futureMasked S K j i) ∧
      ∀ i,∑ j,futureMasked S K i j≤C := by
  refine ⟨?_,?_,?_⟩
  · intro i j; unfold futureMasked; split <;> simp [hK]
  · intro i j; unfold futureMasked
    by_cases h : i∈S ∧ j∈S ∧ i≠j
    · rw [if_pos h,if_pos ⟨h.2.1,h.1,h.2.2.symm⟩,hKs]
    · have hn : ¬(j∈S ∧ i∈S ∧ j≠i) := fun hh=>h ⟨hh.2.1,hh.1,hh.2.2.symm⟩
      rw [if_neg h,if_neg hn]
  · intro i
    by_cases hi : i∈S
    · have he : (∑ j,futureMasked S K i j)=∑ j∈S.erase i,K i j := by
        rw [show S.erase i=univ.filter (fun j=>j∈S ∧ i≠j) by ext j; simp [ne_comm,and_comm],sum_filter]
        apply sum_congr rfl; intro j _
        simp only [futureMasked,hi,true_and]
      exact he.le.trans (hrow i hi)
    · simp [futureMasked,hi,hC]

/-- Adaptive mask for the two tuple families. The sources k and l
are frozen, and the visit endpoints i,j are in the final list. -/
noncomputable def futureQuadMask {N : ℕ} (S S₀ : Finset (Fin N)) (p : FutureQuad N) : ℝ :=
  if p.1∈S ∧ p.2.1∈S ∧ p.2.2.1∈S₀ ∧ p.2.2.2∈S₀ then 1 else 0

theorem future_quad_mask_bounds {N : ℕ} (S S₀ : Finset (Fin N)) (p : FutureQuad N) :
    0≤futureQuadMask S S₀ p ∧ futureQuadMask S S₀ p≤1 := by
  unfold futureQuadMask; split <;> norm_num

theorem future_star_mask {α : Type} {N : ℕ} (S S₀ : Finset (Fin N)) (hsub : S⊆S₀)
    (J B : α→α→ℝ) (Z : Fin N→α) (p : FutureQuad N) :
    futureQuadMask S S₀ p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z=
      futureMasked S (fun i j=>J (Z i) (Z j)) p.1 p.2.1*
      futureMasked S₀ (fun i j=>B (Z i) (Z j)) p.1 p.2.2.1*
      futureMasked S₀ (fun i j=>B (Z i) (Z j)) p.1 p.2.2.2 := by
  rcases p with ⟨i,j,k,l⟩
  dsimp only [futureQuadMask,futureStarTerm,futureMasked]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hk : k∈S₀ <;> by_cases hl : l∈S₀ <;>
    by_cases hij : i=j <;> by_cases hik : i=k <;> by_cases hil : i=l <;>
    (simp [hi,hj,hk,hl,hij,hik,hil] <;> try simp [hsub hi])

theorem future_chain_mask {α : Type} {N : ℕ} (S S₀ : Finset (Fin N)) (hsub : S⊆S₀)
    (J B : α→α→ℝ) (Z : Fin N→α) (p : FutureQuad N) :
    futureQuadMask S S₀ p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z=
      futureMasked S (fun i j=>J (Z i) (Z j)) p.1 p.2.1*
      futureMasked S₀ (fun i j=>B (Z i) (Z j)) p.1 p.2.2.1*
      futureMasked S₀ (fun i j=>B (Z i) (Z j)) p.2.2.1 p.2.2.2 := by
  rcases p with ⟨i,j,k,l⟩
  dsimp only [futureQuadMask,futureChainTerm,futureMasked]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hk : k∈S₀ <;> by_cases hl : l∈S₀ <;>
    by_cases hij : i=j <;> by_cases hik : i=k <;> by_cases hkl : k=l <;>
    (simp [hi,hj,hk,hl,hij,hik,hkl] <;> try simp [hsub hi])

end ChaosF.Proofs
