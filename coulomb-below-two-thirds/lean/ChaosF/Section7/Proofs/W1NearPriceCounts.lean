module
public import ChaosF.Section7.Proofs.W1NearVisit
public import ChaosF.Section7.Proofs.W1NearRelations
public import ChaosF.Section7.Proofs.W1NearPastCard

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

theorem w1_near_fine_price_count {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z Λ : ℝ) (S : Finset (Fin N))
    (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z) (hspd : 0<scBf N)
    (hN : 0<N) (hV : Visits F L back Z (ypos F L back Z) κ Λ S) :
    charge N/z^2*((S ×ˢ S).filter fun e=>w1NearFine F L back Z κ z S e.1 e.2).card≤Λ*N*scTau N := by
  have H := w1_near_visit_card F L back Z κ Λ S hV z hz hz₀ hspd hN
  have he : ((S ×ˢ S).filter fun e=>w1NearFine F L back Z κ z S e.1 e.2)=
      ((S.product S).filter fun e=>Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2) := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨hm,hR⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm,hR.2.2⟩
    · intro h
      obtain ⟨hm,hR⟩ := Finset.mem_filter.mp h
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
      exact Finset.mem_filter.mpr ⟨hm,hi,hj,hR⟩
  rw [he]
  have hq : 0≤charge N/z^2 := by unfold charge; positivity
  exact (mul_le_mul_of_nonneg_left H hq).trans_eq (by unfold charge; field_simp <;> ring)

theorem w1_near_past_price_count {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S S₀ : Finset (Fin N)) (hS : S⊆S₀) (s v w Λ : ℝ)
    (hB : 0≤charge N/(v*w))
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l)
    (hPast : ∑ i∈S₀,∑ l∈S₀.erase i,bn F L back Z S₀ i l≤Λ*N*(4*L.sq)) :
    charge N/(v*w)*((S ×ˢ S₀).filter fun e=>w1NearPastRel F L back Z S₀ s v w e.1 e.2).card≤Λ*N*(4*L.sq) :=
  (w1_near_past_card F L back Z S S₀ hS (w1NearPastRel F L back Z S₀ s v w) _ hB
    (fun _ _ h=>⟨h.1,h.2.2.1⟩) hnon).trans hPast

end ChaosF.Proofs
