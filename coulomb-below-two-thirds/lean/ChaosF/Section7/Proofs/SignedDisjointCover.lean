module

public import ChaosF.Section7.Proofs.SignedCoverBudgets

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- Distinct edges of a matching have four different endpoints. These
are exactly the placements to which the restoration tuple tests apply. -/
def SignedEdgeDisjoint {ι : Type*} (e d : ι × ι) : Prop :=
  e.1 ≠ d.1 ∧ e.1 ≠ d.2 ∧ e.2 ≠ d.1 ∧ e.2 ≠ d.2

theorem signed_matching_disjoint {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) {e d} (hed : e ≠ d) : SignedEdgeDisjoint (M e) (M d) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun h => hed (Sum.inl.inj (hM (show (M e).1=(M d).1 from h)))
  · intro h
    have h' : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inr d := hM h
    cases h'
  · intro h
    have h' : (Sum.inr e : Fin n ⊕ Fin n) = Sum.inl d := hM h
    cases h'
  · exact fun h => hed (Sum.inr.inj (hM (show (M e).2=(M d).2 from h)))

noncomputable def signedDisjointWeight {ι : Type*} (w : (ι × ι) → (ι × ι) → ℝ)
    (e d : ι × ι) : ℝ := by
  classical
  exact if SignedEdgeDisjoint e d then max 0 (w e d) else 0

theorem signed_disjoint_weight_nonneg {ι : Type*} (w : (ι × ι) → (ι × ι) → ℝ)
    (e d : ι × ι) : 0 ≤ signedDisjointWeight w e d := by
  unfold signedDisjointWeight
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Restrict the whole-list budgets to a colour, testing restoration
prices only for disjoint edges even on the whole list. -/
theorem signed_colour_disjoint_budget {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (hM₀ : Function.Injective M)
    (hmem : ∀ e, (M e).1∈S ∧ (M e).2∈S ∧ (M e).1<(M e).2 ∧ SufVisit F L A Zh (M e).1 (M e).2)
    (hNA : NonAdj F L.I.a A Zh M)
    (hfirst : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, edgeDprime (F:=F) L χ Zh e ≤ Λ*(N*scTau N^4*L.sq))
    (hsecond : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, (edgeDprime (F:=F) L χ Zh e)^2 ≤ Λ*(scTau N^2*(N*scTau N^3*gg N)*L.sq^2))
    (hprice₁ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Zh e d) e d  ≤ 
        Λ*(N*scTau N^4*L.sq*ff N))
    (hprice₂ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e,
        signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*edgeBprime (F:=F) L.I.a Zh e d) e d ≤ 
        Λ*(N*scTau N^6*L.sq*ff N)) :
    SignMatch F L χ A Λ Zh S M := by
  classical
  let E := signedSuffixEdges (F:=F) L A Zh S
  have hME (e : Fin n) : M e∈E := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨(hmem e).1,(hmem e).2.1⟩,(hmem e).2.2⟩
  have hq : 0 ≤ charge N/scRf N^2 := by unfold charge; positivity
  refine ⟨hM,fun e => ⟨(hmem e).1,(hmem e).2.1⟩,fun e => (hmem e).2.2.2,hNA,?_ ,?_ ,?_ ,?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (signed_restrict_nonneg_sum E M hM₀ hME _ (fun e _ => edge_dprime_nonneg L χ Zh e)) hq).trans hfirst
  · exact (mul_le_mul_of_nonneg_left
      (signed_restrict_nonneg_sum E M hM₀ hME _ (fun e _ => sq_nonneg (edgeDprime (F:=F) L χ Zh e))) hq).trans hsecond
  · refine (mul_le_mul_of_nonneg_left ?_ hq).trans hprice₁
    refine le_trans ?_ (signed_restrict_nonneg_pair_sum E M hM₀ hME
      (signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Zh e d))
      (fun _ _ _ _ => signed_disjoint_weight_nonneg _ _ _))
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro d hd
    rw [signedDisjointWeight,if_pos (signed_matching_disjoint M hM (Finset.mem_erase.mp hd).1.symm),
      edge_cprime_eq]
    exact le_max_right _ _
  · refine (mul_le_mul_of_nonneg_left ?_ hq).trans hprice₂
    refine le_trans ?_ (signed_restrict_nonneg_pair_sum E M hM₀ hME
      (signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*edgeBprime (F:=F) L.I.a Zh e d))
      (fun _ _ _ _ => signed_disjoint_weight_nonneg _ _ _))
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro d hd
    rw [signedDisjointWeight,if_pos (signed_matching_disjoint M hM (Finset.mem_erase.mp hd).1.symm),
      edge_cprime_eq,edge_bprime_eq]
    exact le_max_right _ _

/-- Assemble the signed matching cover with disjoint restoration tuples. -/
theorem signed_assign_disjoint_cover {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
    (hwin : Icc L.I.b L.T'⊆Icc F.α F.θ) (D : ℕ) (hD : Λ ≤ (D:ℝ))
    (Λ' : ℝ) (hΛ : (↑(2*D*(D+1)+1) : ℝ) ≤ Λ')
    (hfirst : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, edgeDprime (F:=F) L χ Zh e ≤ Λ'*(N*scTau N^4*L.sq))
    (hsecond : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, (edgeDprime (F:=F) L χ Zh e)^2 ≤ Λ'*(scTau N^2*(N*scTau N^3*gg N)*L.sq^2))
    (hprice₁ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Zh e d) e d  ≤ 
        Λ'*(N*scTau N^4*L.sq*ff N))
    (hprice₂ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e,
        signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*edgeBprime (F:=F) L.I.a Zh e d) e d ≤ 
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
  exact signed_colour_disjoint_budget L χ A Λ' Zh S (M r) hmatch hInj hmem hNA hfirst hsecond hprice₁ hprice₂

end ChaosF.S7
