module

public import ChaosF.Section9.Proofs.LngCModerateCover
public import ChaosF.Section9.Proofs.LngCModerateTwo

/-! Use the matching cover to reduce moderate contacts to a separated two-visit count. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest eH live sc)
open S9 Set Classical

/-- A target with a moderate contact either lies in the cover or hits the paired visit lists. -/
theorem lngC_mod_contacts {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hm : 2 ≤ P.m)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (hC : 0 < P.C) (hl : logScale N ≤ (N : ℝ) ^ P.κ)
    (hCR : 16 * P.CR ≤ (N : ℝ) ^ P.κ) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hR : Ready P D T pad Cf cf f)
    (D' : ℝ) (hD' : sc (eH - 1 / 1000) N ≤ D') (hK : likelihoodScale N ≤ D.k * (sc xD N / D'))
    (x : ℝ) (hx : x ∈ Icc xe xD) (L : Finset VisitTest) (hL : FinalList P D D' x L) :
    ((live D.O fun i => ∃ j, j ∉ D.O ∧ i ≠ j ∧ lngC_mod_contact P D x L i j).card : ℝ) ≤
      (12 * P.m₀ * P.C + P.C * (2 * (12 * P.m₀ * P.C) + 2)) *
        (D.k * (sc xD N / D') / logScale N) := by
  let K := D.k * (sc xD N / D') / logScale N
  let C : ℝ := 12 * P.m₀ * P.C
  obtain ⟨W, hW, hcover⟩ := lngC_mod_cover hN P D hm hκ hC hl hR.physical.beta hR.lists.partner
    hR.physical.omitted hR.launch.size D' hK x hx L hL
  obtain ⟨A, hAcard, hA, hrecord⟩ := lngC_mod_record hN P hm hκ D hR.box x hx L W
  let S := live D.O fun i => ∃ j, j ∉ D.O ∧ i ≠ j ∧ lngC_mod_contact P D x L i j
  let F := live D.O fun i => ∃ τ ∈ A, ∃ τ' ∈ L, ∃ u u', sc (xT + x - xD) N ≤ |u - u'| ∧
    Hits P D τ u i ∧ Hits P D τ' u' i
  have hsub : S ⊆ W ∪ F := by
    intro i hi
    simp only [S, live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hiO, j, hjO, hne, hcontact⟩ := hi
    rcases hcover i j hiO hjO hne hcontact with hiW | hjW
    · exact Finset.mem_union_left _ hiW
    · apply Finset.mem_union_right W
      simp only [F, live, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hiO, hrecord i j hjW hcontact⟩
  have hk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _ : 0 ≤ likelihoodScale N).trans hR.k_low
  have hF : (F.card : ℝ) ≤ P.C * (2 * A.card + 2 * K) :=
    lngC_mod_two hN P D hm hR.physical.beta hk hR.k_up hCR hκ hC hl hR.lists.two D' hD' hK x hx L hL A hA
  have hA' : (A.card : ℝ) ≤ C * K := (Nat.cast_le.mpr hAcard).trans hW
  calc
    (S.card : ℝ) ≤ (W.card : ℝ) + F.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le W F)
    _ ≤ C * K + P.C * (2 * (C * K) + 2 * K) :=
      add_le_add hW (hF.trans (mul_le_mul_of_nonneg_left (by linarith only [hA']) hC.le))
    _ = _ := by dsimp only [C, K]; ring

end ChaosF.Proofs
