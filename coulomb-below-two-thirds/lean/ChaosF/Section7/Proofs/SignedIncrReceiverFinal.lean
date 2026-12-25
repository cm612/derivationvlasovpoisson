module

public import ChaosF.Section7.Proofs.SignedIncrReceiverSum
public import ChaosF.Section7.Proofs.SignedIncrSupportFromRows
public import ChaosF.Section7.Proofs.SignedIncrRestoreProof
public import ChaosF.Section7.Proofs.SignedIncrFinal
public import ChaosF.Section7.Proofs.SignedListEventsPhysical
public import ChaosF.Section6.Proofs.CanonShift
public import ChaosF.Section6.Proofs.CoarseTests

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

theorem signed_sum_with_receivers (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) →
      F.OffGood N L.I.a a fun Zh ξ => ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ S ⊆ F.canon L.I.a (shift Zh ξ) A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L χ Zh (shift Zh ξ) i j| ≤ tiny L c ∧
        ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L χ Zh (shift Zh ξ) i j| ≤ C * logScale N ^ m * sStar2 F.E N := by
  have hA' : 20 ≤ A+4 := by linarith
  have hCanon : SignedCanonInput P Bs T pad Cf cf A := by
    intro m
    obtain ⟨N₀,h₀⟩ := canon_shift_proof P hP Bs T pad Cf cf A hA m
    exact ⟨N₀,fun F N s hN hF Z ξ hξ => (h₀ F N s hN hF Z ξ hξ).2.1⟩
  exact signed_receiver_sum_proof P hP Bs T pad Cf cf χ hχ A hA Cl ml
    (offset_density_proof P hP Bs T pad Cf cf)
    (signed_matchings_of_list_events P Bs T pad Cf cf χ (A+4) Cl ml
      (signed_list_events_physical P hP Bs T pad Cf cf χ hχ (A+4) hA' Cl ml
        (coarse_tests_proof P hP Bs T pad Cf cf (A+4) hA')))
    (fun C m => incr_mean_proof P hP Bs T pad Cf cf χ hχ (A+4) hA' C m Cl ml)
    (fun C m => incr_restore_proof P Bs T pad Cf cf χ hP hχ (A+4) hA' C m Cl ml)
    (signed_support_from_rows P hP Bs T pad Cf cf χ (A+4) hA' Cl ml)
    (fun F _ L hF hL => signed_incr_measurable P hP Bs T pad Cf cf χ hχ F L hF hL.1)
    hCanon

end ChaosF.S7
