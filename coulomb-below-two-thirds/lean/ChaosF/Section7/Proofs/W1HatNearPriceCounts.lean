module
public import ChaosF.Section7.Proofs.W1HatVisit
public import ChaosF.Section7.Proofs.W1HatNearRelations
public import ChaosF.Section7.Proofs.W1NearPriceCounts

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

theorem w1_hat_fine_price_count {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos) (κ z Λ : ℝ) (S : Finset (Fin N))
    (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z) (hspd : 0<scBf N)
    (hN : 0<N) (hV : Visits F L back Z PredY κ Λ S) :
    charge N/z^2*((S ×ˢ S).filter fun e=>w1HatNearFine F L back Z PredY κ z S e.1 e.2).card≤Λ*N*scTau N := by
  have H := w1_hat_visit_card F L back Z PredY κ Λ S hV z hz hz₀ hspd hN
  have he : ((S ×ˢ S).filter fun e=>w1HatNearFine F L back Z PredY κ z S e.1 e.2)=
      ((S.product S).filter fun e=>Fine F L back Z PredY κ z (Icc L.I.b L.T') e.1 e.2) := by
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

end ChaosF.Proofs
