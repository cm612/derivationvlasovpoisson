module

public import RieszChaos.ProofsB.Sign.SignZero

/-!
# The frozen `lemma_sign` conclusion at zero offsets

Packages `lemma_sign_zero_offsets` with the unconditional integrability half
`integrable_signProduct`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

theorem lemma_sign_at_zero_offsets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧
        ∀ N ≥ N₁, ∀ blocks : Fin r → SignBlock N,
          SignBlocksDisjoint blocks →
          (∀ e, (blocks e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (blocks e) zi zk| ≤
              KΘ η' * (N : ℝ) ^ η' *
                (if (blocks e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Set.Icc (0 : ℝ) T,
            Integrable (signProduct row χ flow n blocks s (fun _ => (0 : ℝ)))
              (productLaw f s N) ∧
            |∫ Z : Config N,
                signProduct row χ flow n blocks s (fun _ => (0 : ℝ)) Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  obtain ⟨n₀, hn₀, hzero⟩ := lemma_sign_zero_offsets hα hf row hrow hd χ hχ r hr
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn flow KΘ NΘ η hη
  obtain ⟨C, N₁, hC0, hbound⟩ := hzero n hn flow KΘ NΘ η hη
  refine ⟨C, max N₁ (max 1 (NΘ 1)), hC0, ?_⟩
  intro N hN blocks hdisj hvalid hΘbound s hs
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N :=
    le_trans (le_max_left 1 (NΘ 1)) (le_trans (le_max_right N₁ _) hN)
  have hNΘ : NΘ 1 ≤ N :=
    le_trans (le_max_right 1 (NΘ 1)) (le_trans (le_max_right N₁ _) hN)
  have hHpos : 0 < signH row N := signH_pos row hN1
  have hint := integrable_signProduct (α := α) (T := T) (f := f)
    hα hf row hrow (χ := χ) hχ n flow hN1 blocks hvalid KΘ NΘ hNΘ
    hΘbound hs (fun _ => (0 : ℝ)) (fun _ => by exact ⟨le_rfl, hHpos.le⟩)
  exact ⟨hint, hbound N hN₁ blocks hdisj hvalid hΘbound s hs⟩

end RieszChaos
