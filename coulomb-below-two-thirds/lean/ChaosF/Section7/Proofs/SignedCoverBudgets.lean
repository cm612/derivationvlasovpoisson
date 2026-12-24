module
public import ChaosF.Section7.Proofs.SignedInducedCover
public import ChaosF.Section7.Proofs.SignedRestrictWeights
public import ChaosF.Section7.Proofs.SignedWeights

@[expose] public section
namespace ChaosF.S7
open Set S6

noncomputable def signedSuffixEdges {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Zh : Config N) (S : Finset (Fin N)) : Finset (Fin N × Fin N) := by
  classical
  exact (S ×ˢ S).filter (fun p => p.1<p.2 ∧ SufVisit F L A Zh p.1 p.2)

noncomputable def edgeDprime {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (e : Fin N × Fin N) : ℝ :=
  dprime F L χ Zh e.1 e.2 + dprime F L χ Zh e.2 e.1

noncomputable def edgeCprime {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (e d : Fin N × Fin N) : ℝ :=
  cpair F L χ Zh (fun k : Fin 2 => if k=0 then e else d) 0 1

noncomputable def edgeBprime {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (e d : Fin N × Fin N) : ℝ :=
  bpair F s Zh (fun k : Fin 2 => if k=0 then e else d) 0 1

theorem edge_dprime_nonneg {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N)
    (e : Fin N × Fin N) : 0 ≤ edgeDprime (F:=F) L χ Zh e :=
  signed_dpair_nonneg F L χ Zh (fun _ : Fin 1 => e) 0

theorem edge_cprime_eq {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (e d : Fin n) :
    edgeCprime (F:=F) L χ Zh (M e) (M d)=cpair F L χ Zh M e d := by
  simp [edgeCprime,cpair]

theorem edge_bprime_eq {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (e d : Fin n) :
    edgeBprime (F:=F) s Zh (M e) (M d)=bpair F s Zh M e d := by
  simp [edgeBprime,bpair]

/-- Nonnegative budgets on all retained suffix edges pass to each
induced matching. The final price can be safely capped below by zero
off the matching, where its legs might share vertices. -/
theorem signed_colour_budget {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (hM₀ : Function.Injective M)
    (hmem : ∀ e, (M e).1∈S ∧ (M e).2∈S ∧ (M e).1<(M e).2 ∧ SufVisit F L A Zh (M e).1 (M e).2)
    (hNA : NonAdj F L.I.a A Zh M)
    (hfirst : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, edgeDprime (F:=F) L χ Zh e ≤ Λ*(N*scTau N^4*L.sq))
    (hsecond : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, (edgeDprime (F:=F) L χ Zh e)^2 ≤ Λ*(scTau N^2*(N*scTau N^3*gg N)*L.sq^2))
    (hprice₁ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e, max 0 (edgeCprime (F:=F) L χ Zh e d)  ≤ 
        Λ*(N*scTau N^4*L.sq*ff N))
    (hprice₂ : let E := signedSuffixEdges (F:=F) L A Zh S
      charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e,
        max 0 ((edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*edgeBprime (F:=F) L.I.a Zh e d)  ≤ 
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
      (fun e d => max 0 (edgeCprime (F:=F) L χ Zh e d)) (fun _ _ _ _ => le_max_left _ _))
    simp_rw [edge_cprime_eq]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_max_right _ _
  · refine (mul_le_mul_of_nonneg_left ?_ hq).trans hprice₂
    refine le_trans ?_ (signed_restrict_nonneg_pair_sum E M hM₀ hME
      (fun e d => max 0 ((edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*edgeBprime (F:=F) L.I.a Zh e d))
      (fun _ _ _ _ => le_max_left _ _))
    simp_rw [edge_cprime_eq,edge_bprime_eq]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_max_right _ _

end ChaosF.S7
