module
public import ChaosF.Section7.Proofs.W1HatNearEvent
public import ChaosF.Section7.Proofs.W1HatWindowCounts
public import ChaosF.Section7.Proofs.W1HatNearRelations

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- Applying the common tree event to the actual retained/frozen
quadruples. Every coordinate avoids O because a past edge from a
retained receiver avoids O at its other endpoint. -/
theorem w1_hat_tree_apply {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos) (s κ A z : ℝ) (O S S₀ : Finset (Fin N))
    (E : W1HatNearEvent F L back Z PredY K s κ A O)
    (hS : S⊆S₀) (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (hLen : F.θ-F.α≤scTau N)
    (hSpeed : ∀ i∈S₀,‖(Z i).2‖≤logScale N^2)
    (e f : W1NearIndex K) (c : Fin 4) (hc : c=0∨c=2) (hz : z∈shells F.E N)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      w1HatNearFine F L back Z PredY κ z S (x 0) (x 1) ∧
      w1NearHit F L back Z (w1NearY N K e) (w1NearU N K e) (x 0) (x 2) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x c) (x 3))
    (D : ℕ) (hdeg : ∀ k,(𝒮.filter fun x=>∃ i,x i=k).card≤D) :
    (𝒮.card:ℝ)≤A*((N:ℝ)^4*(scTau N*z^2)*
        (scTau N*(w1NearY N K e)^2*(w1NearU N K e*min 1 (w1NearU N K e^3)))*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D := by
  refine E.tree e f c hc z hz 𝒮 ?_ ?_ D hdeg
  · intro x hx i
    obtain ⟨hinj,h₀,h₁,h₂,h₃,hf,hH,hQ⟩ := h𝒮 x hx
    have hxc : x c∈S := by rcases hc with rfl|rfl <;> assumption
    fin_cases i
    · exact hD _ h₀
    · exact hD _ h₁
    · exact hD _ h₂
    · exact hPD _ hxc _ hQ.1
  · intro x hx
    obtain ⟨hinj,h₀,h₁,h₂,h₃,hf,hH,hQ⟩ := h𝒮 x hx
    obtain ⟨t,ht,hxpos,hvel⟩ := hH
    refine ⟨hinj,hf.2.2,?_ ,⟨t,⟨ht.1,by linarith [ht.2,hLen]⟩,hxpos,hvel⟩,hQ.2.1⟩
    · intro j
      fin_cases j
      · exact hSpeed _ (hS h₀)
      · exact hSpeed _ (hS h₁)
      · exact hSpeed _ (hS h₂)
      · exact hSpeed _ h₃


/-- Shared receiver triple projected from any quadruple set, also
valid in the far derivative branch where no middle visit is imposed. -/
theorem w1_hat_triple_apply {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos) (s κ A z : ℝ) (O S S₀ : Finset (Fin N))
    (E : W1HatNearEvent F L back Z PredY K s κ A O)
    (hS : S⊆S₀) (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (hSpeed : ∀ i∈S₀,‖(Z i).2‖≤logScale N^2)
    (f : W1NearIndex K) (hz : z∈shells F.E N)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 3∈S₀ ∧
      w1HatNearFine F L back Z PredY κ z S (x 0) (x 1) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x 0) (x 3))
    (D : ℕ) (hdeg : ∀ k,((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).filter fun x=>∃ i,x i=k).card≤D) :
    ((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).card:ℝ)≤A*((N:ℝ)^3*(scTau N*z^2)*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D := by
  refine E.triple f z hz _ ?_ ?_ D hdeg
  · intro x hx i
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,h₀,h₁,h₃,hf,hQ⟩ := h𝒮 t ht
    fin_cases i
    · exact hD _ h₀
    · exact hD _ h₁
    · exact hPD _ h₀ _ hQ.1
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,h₀,h₁,h₃,hf,hQ⟩ := h𝒮 t ht
    refine ⟨?_ ,hf.2.2,?_ ,hQ.2.1⟩
    · have hg : Function.Injective (![0,1,3] : Fin 3→Fin 4) := by decide
      have heq : (![t 0,t 1,t 3] : Fin 3→Fin N)=t ∘ (![0,1,3] : Fin 3→Fin 4) := by
        funext i
        fin_cases i <;> rfl
      rw [heq]
      exact hi.comp hg
    · intro i
      fin_cases i
      · exact hSpeed _ (hS h₀)
      · exact hSpeed _ (hS h₁)
      · exact hSpeed _ h₃

end ChaosF.Proofs
