module

public import ChaosF.Section7.Proofs.MarkerInputs
public import ChaosF.Section6.Proofs.InitialFinalScales
public import ChaosF.Section7.Proofs.MkrCaseF

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

/-- The three inputs of `marker_case` taken as hypotheses: `marker_mean`, `marker_restore` and `marker_matchings`, in their exact form. -/
abbrev MkrCaseInputs (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) : Prop :=
  (∀ (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ), MarkerMeanInput P Bs T pad Cf cf hP A hA C m) ∧
  (∀ (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ), MarkerRestoreInput P Bs T pad Cf cf hP A hA C m) ∧
  (∀ (A : ℝ) (hA : 20 ≤ A), ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
    ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧ ∀ Zh ∈ G, ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S ∧
        ∃ K : ℕ, (K : ℝ) ≤ C * logScale N ^ m ∧ ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N) (w : ∀ r, Fin (n r) → Fin N), (∀ r, MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' (M r) (w r)) ∧
          ∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh A (Icc t₁ t₂) i j → (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
            ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i))

/-- **The three marker estimates on one array** (statement of `marker_case` in `SignedNodes`, with its three inputs as
hypotheses), proved from `mkr_case_assemble` (matchings at radius `A + 4`, decomposition `mkr_case_decomp`). -/
theorem marker_case_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (H : MkrCaseInputs P Bs T pad Cf cf hP) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
    ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ → ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f s N) G ∧ ∀ Z ∈ G,
      |F.PiC A m₁ s Z E₁ (Icc t₁ t₂) - F.PiC A m₁ s Z E₂ (Icc t₁ t₂)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * h₀) := by
  refine ⟨20, le_rfl, fun A hA => ?_⟩
  obtain ⟨m₀, hm₀⟩ := H.2.2 (A + 4) (by linarith)
  refine ⟨m₀, fun m₁ hm₁ => ?_⟩
  exact mkr_case_assemble P hP Bs T pad Cf cf A hA m₁ (by linarith)
    (fun C m => H.1 (A + 4) (by linarith) C m) (fun C m => H.2.1 (A + 4) (by linarith) C m)
    (fun a ha => hm₀ m₁ hm₁ a ha)

end ChaosF.S7
