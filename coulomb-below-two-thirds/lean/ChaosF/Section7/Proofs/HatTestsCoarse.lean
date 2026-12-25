module

public import ChaosF.Section6.Proofs.CoarseTests

/-! # The coarse survivor lives on the hatted marks -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal

/-- Reserve the hatted witness independently of any tests pulled back
from the reconstructed physical array. Its deleted labels can then be
charged once for every translated clause. -/
theorem hat_tests_coarse_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∃ G : Set (Config N),
        SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧
        ∀ Zh ∈ G, ∃ S : Finset (Fin N), F.Coarse s Zh A (C * logScale N ^ m) S := by
  obtain ⟨m₀, hc⟩ := coarse_tests_proof P hP Bs T pad Cf cf A hA
  obtain ⟨C, hC, m, N₀, he⟩ := hc m₀ le_rfl a ha
  refine ⟨C, hC, m, N₀, fun F N s hn hF => ?_⟩
  obtain ⟨G, hG, h⟩ := he F N s hn hF (F.hatLaw N s) (Or.inl rfl)
  refine ⟨G, hG, fun Zh hz => ?_⟩
  obtain ⟨_, S, _, hS⟩ := h Zh hz
  exact ⟨S, hS⟩

end ChaosF.Proofs
