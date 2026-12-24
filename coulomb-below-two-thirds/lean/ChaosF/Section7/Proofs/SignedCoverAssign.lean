module
public import ChaosF.Section7.Proofs.SignedCoverBudgets

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- A deterministic assembly of the signed matching interface.
The only inputs beyond the coarse graph are the four whole-list
probabilistic budgets and the numerical color count. -/
theorem signed_assign_cover {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
    (hwin : Icc L.I.b L.T'⊆Icc F.α F.θ) (D : ℕ) (hD : Λ ≤ (D:ℝ))
    (Λ' : ℝ) (hΛ : (↑(2*D*(D+1)+1) : ℝ) ≤ Λ')
    (hfirst : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, edgeDprime (F:=F) L χ Zh e ≤ Λ'*(N*scTau N^4*L.sq))
    (hsecond : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, (edgeDprime (F:=F) L χ Zh e)^2 ≤ Λ'*(scTau N^2*(N*scTau N^3*gg N)*L.sq^2))
    (hprice₁ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e, max 0 (edgeCprime (F:=F) L χ Zh e d)  ≤ 
        Λ'*(N*scTau N^4*L.sq*ff N))
    (hprice₂ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e,
        max 0 ((edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*edgeBprime (F:=F) L.I.a Zh e d)  ≤ 
        Λ'*(N*scTau N^6*L.sq*ff N)) :
    ∃ K : ℕ, (K:ℝ) ≤ Λ' ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N),
      (∀ r, SignMatch F L χ A Λ' Zh S (M r)) ∧
      ∀ i∈S, ∀ j∈S, i<j → SufVisit F L A Zh i j →
        ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2=(i,j) ∨ M p.1 p.2=(j,i) := by
  obtain ⟨n,M,hM,hh⟩ := signed_induced_cover L A Λ Zh S hS hwin D hD
  refine ⟨2*D*(D+1)+1,hΛ,n,M,?_,hh⟩
  intro r
  obtain ⟨hmatch,hNA,hmem⟩ := hM r
  have hInj : Function.Injective (M r) := by
    intro e d he
    exact Sum.inl.inj (hmatch (show (M r e).1=(M r d).1 from congrArg Prod.fst he))
  exact signed_colour_budget L χ A Λ' Zh S (M r) hmatch hInj hmem hNA hfirst hsecond hprice₁ hprice₂

end ChaosF.S7
