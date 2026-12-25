module

public import ChaosF.Section9.Proofs.LngCModeratePath
public import ChaosF.Section9.Proofs.LngCPushMatch

/-! # Recording the paths of matched partners at one level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Set Classical

def lngC_mod_contact {N : ℕ} (P : Pm) (D : Block N) (x : ℝ) (L : Finset VisitTest)
    (i j : Fin N) : Prop :=
  ¬ Sec D i ∧ ∃ τ ∈ L, ∃ u₂, Hits P D τ u₂ i ∧ ∃ u₁ ∈ Icc 0 (2 * sc xT N),
    u₁ + sc (xT + x - xD) N ≤ u₂ ∧
    ‖(D.bar u₁ i).2 - (D.bar u₁ j).2‖ ≤ P.Lv N * sc (xVp x) N ∧
    ‖(D.bar u₁ i).1 - (D.bar u₁ j).1‖ ≤ P.Lv N *
      (if Sec D j then sc (xT + xf) N else sc (xT + xD) N)

theorem lngC_mod_record {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hm : 2 ≤ P.m)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (D : Block N)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2) (x : ℝ) (hx : x ∈ Icc xe xD)
    (L : Finset VisitTest) (W : Finset (Fin N)) :
    ∃ A : Finset VisitTest, A.card ≤ W.card ∧
      (∀ τ ∈ A, LOk P D τ ∧ τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * sc (xT + x - xD) N ∧
        cost τ = (2 * sc xT N) * (P.Lv N * sc (xT + xf) N) ^ 2) ∧
      ∀ i j, j ∈ W → lngC_mod_contact P D x L i j →
        ∃ τ ∈ A, ∃ τ' ∈ L, ∃ u u', sc (xT + x - xD) N ≤ |u - u'| ∧
          Hits P D τ u i ∧ Hits P D τ' u' i := by
  choose τ hτ using lngC_mod_path hN P hm hκ D hbox x hx
  refine ⟨W.image τ,Finset.card_image_le,?_,?_⟩
  · intro σ hσ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨(hτ j).1,(hτ j).2.1,(hτ j).2.2.1⟩
  intro i j hj h
  obtain ⟨_,σ,hσ,v,hv,u,hu,hsep,hvel,hpos⟩ := h
  exact ⟨τ j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,σ,hσ,u,v,
    le_trans (by linarith : sc (xT + x - xD) N ≤ -(u - v)) (neg_le_abs _),
    (hτ j).2.2.2 i u hu hpos hvel,hv⟩

end ChaosF.Proofs
