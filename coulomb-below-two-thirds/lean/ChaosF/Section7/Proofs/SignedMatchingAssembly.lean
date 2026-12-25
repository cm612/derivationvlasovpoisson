module

public import ChaosF.Section7.OuterRestartDefs
public import ChaosF.Section7.Proofs.SignedCoverScale
public import ChaosF.Section7.Proofs.SignedSuffixEncounter

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The four scalar budgets on a retained list, before choosing colours.
Restoration sums use only disjoint edges. -/
structure SignedListBudgets (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) : Prop where
  first : let E := signedSuffixEdges (F:=F) L A Zh S
    charge N/scRf N^2 * ∑ e∈E, edgeDprime (F:=F) L χ Zh e ≤ Λ*(N*scTau N^4*L.sq)
  second : let E := signedSuffixEdges (F:=F) L A Zh S
    charge N/scRf N^2 * ∑ e∈E, (edgeDprime (F:=F) L χ Zh e)^2 ≤
      Λ*(scTau N^2*(N*scTau N^3*gg N)*L.sq^2)
  price₁ : let E := signedSuffixEdges (F:=F) L A Zh S
    charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e,
      signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Zh e d) e d ≤
        Λ*(N*scTau N^4*L.sq*ff N)
  price₂ : let E := signedSuffixEdges (F:=F) L A Zh S
    charge N/scRf N^2 * ∑ e∈E, ∑ d∈E.erase e,
      signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*
        edgeBprime (F:=F) L.I.a Zh e d) e d ≤ Λ*(N*scTau N^6*L.sq*ff N)

/-- The exact signed matching conclusion from an event providing the
whole-list budgets. The exponent and constant absorb the induced
colour count with no change to the survivor set. -/
theorem signed_matchings_of_list_events (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A Cl : ℝ) (ml : ℕ)
    (hbudget : ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
      ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Zh ∈ G, ∃ S ⊆ F.canon L.I.a Zh A m₁, F.Coarse L.I.a Zh A (C*logScale N^m) S ∧
          SignedListBudgets F L χ A (C*logScale N^m) Zh S) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
      ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Zh ∈ G, ∃ S ⊆ F.canon L.I.a Zh A m₁, F.Coarse L.I.a Zh A (C*logScale N^m) S ∧
        ∃ K : ℕ, (K:ℝ) ≤ C*logScale N^m ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N),
          (∀ r, SignMatch F L χ A (C*logScale N^m) Zh S (M r)) ∧
          ∀ i∈S, ∀ j∈S, i<j → SufVisit F L A Zh i j →
            ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2=(i,j) ∨ M p.1 p.2=(j,i) := by
  obtain ⟨m₀,h₀⟩ := hbudget
  refine ⟨m₀,?_⟩
  intro m₁ hm₁ a ha
  obtain ⟨C,hC,m,N₀,hG⟩ := h₀ m₁ hm₁ a ha
  let C₀ := max 1 C
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hC₁ : C ≤ C₀ := le_max_right _ _
  refine ⟨13*C₀^2,by positivity,2*m,N₀,?_⟩
  intro F N L hN hF hOut
  let Λ := C₀*logScale N^m
  let Λ' := 13*C₀^2*logScale N^(2*m)
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hf : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
  have hg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
  have hlog : 1 ≤ logScale N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := coarse_scale_bounds N hF.two
    exact hl
  have hΛ₁ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hlog)
  have hΛ₂ : Λ ≤ Λ' := by
    have he : Λ'=13*Λ^2 := by unfold Λ' Λ; rw [pow_mul,mul_pow]; ring
    rw [he]
    nlinarith [sq_nonneg (Λ-1)]
  have hΛ : C*logScale N^m ≤ Λ' :=
    (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg (by linarith) _)).trans hΛ₂
  obtain ⟨D,hD,hD'⟩ := signed_cover_color_scale Λ hΛ₁
  have hc : (↑(2*D*(D+1)+1) : ℝ) ≤ Λ' := hD'.trans_eq (by unfold Λ' Λ; rw [pow_mul,mul_pow]; ring)
  obtain ⟨G,hSample,hG'⟩ := hG F N L hN hF hOut
  refine ⟨G,hSample,?_⟩
  intro Zh hZh
  obtain ⟨S,hS,hCoarse,hW⟩ := hG' Zh hZh
  refine ⟨S,hS,signed_coarse_widen hCoarse hΛ,?_⟩
  exact signed_assign_disjoint_cover L χ A _ Zh S hCoarse (signed_suffix_subset hOut.1)
    D ((mul_le_mul_of_nonneg_right hC₁ (pow_nonneg (by linarith) _)).trans hD)
    Λ' hc (hW.first.trans (mul_le_mul_of_nonneg_right hΛ (by unfold Restart.sq; positivity)))
    (hW.second.trans (mul_le_mul_of_nonneg_right hΛ (by positivity)))
    (hW.price₁.trans (mul_le_mul_of_nonneg_right hΛ (by unfold Restart.sq; positivity)))
    (hW.price₂.trans (mul_le_mul_of_nonneg_right hΛ (by unfold Restart.sq; positivity)))

end ChaosF.S7
