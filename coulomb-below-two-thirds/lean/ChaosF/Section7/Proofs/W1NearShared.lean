module
public import ChaosF.Section7.Proofs.W1NearEvent
public import ChaosF.Section7.Proofs.W1NearFibreReal
public import ChaosF.Section7.Proofs.W1NearSparse
public import ChaosF.Section7.Proofs.W1NearBudgets

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

variable {N : ℕ}

/-- Counting triples of the shared-receiver branch: third mark is the
frozen past source, not the derivative-tube endpoint. -/
theorem w1_near_shared_triple_card (A S : Finset (Fin N))
    (R Q : Fin N→Fin N→Prop) (D : ℕ)
    (hR₁ : ∀ x,(mkt_nf R A x).card≤D) (hR₂ : ∀ x,(mkt_nb R A x).card≤D)
    (hQ₁ : ∀ x,(mkt_nf Q A x).card≤D) (hQ₂ : ∀ x,(mkt_nb Q A x).card≤D)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,(∀ i,x i∈A) ∧ R (x 0) (x 1) ∧ Q (x 0) (x 3)) :
    let T := 𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))
    ∀ k,(T.filter fun x=>∃ i,x i=k).card≤3*D^2 := by
  intro T
  let h : MktBd A R Q Q D := ⟨hR₁,hR₂,hQ₁,hQ₂,hQ₁,hQ₂⟩
  apply mkt_tuple_degree3 h 0 (Or.inl rfl) T
  intro x hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hA,hR,hQ⟩ := h𝒮 t ht
  refine ⟨?_ ,hR,hQ⟩
  intro i
  fin_cases i <;> apply hA

end ChaosF.Proofs
