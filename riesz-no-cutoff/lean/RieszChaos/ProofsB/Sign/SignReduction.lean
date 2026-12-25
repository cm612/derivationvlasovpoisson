module

public import RieszChaos.ProofsB.Sign.SignBasic

/-!
# Reduction of the frozen `lemma_sign` statement

`SignBasic.integrable_signProduct` proves the integrability conjunct of the
frozen statement.  This module records:

* `lemma_sign_zero_blocks` — the full statement for `r = 0`;
* `lemma_sign_of_abs_bound` — the frozen statement reduced to its remaining
  absolute-value estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

/-- The empty-block (`r = 0`) case of the frozen `lemma_sign` statement. -/
theorem lemma_sign_zero_blocks {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧
        ∀ N ≥ N₁, ∀ blocks : Fin 0 → SignBlock N,
          SignBlocksDisjoint blocks →
          (∀ e, (blocks e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (blocks e) zi zk| ≤
              KΘ η' * (N : ℝ) ^ η' *
                (if (blocks e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin 0 → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) ∧
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              (1 : ℝ) * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ 0 := by
  refine ⟨3, le_rfl, ?_⟩
  intro n hn flow KΘ NΘ η hη
  refine ⟨1, 1, zero_le_one, ?_⟩
  intro N hN blocks hdisj hvalid hΘbound s hs u hu
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  haveI hprob : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw_of_strongProfile hα hf hsprof N
  have hfun : signProduct row χ flow n blocks s u = fun _ : Config N => (1 : ℝ) := by
    funext Z
    simp [signProduct]
  constructor
  · rw [hfun]
    exact integrable_const (1 : ℝ)
  · rw [hfun]
    have hInt : (∫ _ : Config N, (1 : ℝ) ∂(productLaw f s N)) = 1 := by
      simp [integral_const, probReal_univ]
    rw [hInt]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη.le
    simpa [signTripleCount] using hpow

/-- The frozen `lemma_sign` statement reduced to its absolute-value estimate:
the integrability conjunct is supplied by `integrable_signProduct`. -/
theorem lemma_sign_of_abs_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64)
    (hbound : ∃ n₀ : ℕ, 3 ≤ n₀ ∧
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
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r) :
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
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) ∧
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  obtain ⟨n₀, hn₀, hb⟩ := hbound
  refine ⟨n₀, hn₀, fun n hn flow KΘ NΘ η hη => ?_⟩
  obtain ⟨C, N₁, hC0, hCN⟩ := hb n hn flow KΘ NΘ η hη
  refine ⟨C, max N₁ (max 1 (NΘ 1)), hC0, ?_⟩
  intro N hN blocks hdisj hvalid hΘbound s hs u hu
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N :=
    le_trans (le_max_left 1 (NΘ 1)) (le_trans (le_max_right N₁ _) hN)
  have hNΘ : NΘ 1 ≤ N :=
    le_trans (le_max_right 1 (NΘ 1)) (le_trans (le_max_right N₁ _) hN)
  have hint := integrable_signProduct hα hf row hrow hχ n flow hN1 blocks
    hvalid KΘ NΘ hNΘ hΘbound hs u hu
  exact ⟨hint, hCN N hN₁ blocks hdisj hvalid hΘbound s hs u hu⟩


/-- The remaining absolute-value estimate is equivalent to the frozen
statement once the integrability conjunct (`integrable_signProduct`) is
available. -/
theorem abs_bound_of_lemma_sign {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64)
    (hfull : ∃ n₀ : ℕ, 3 ≤ n₀ ∧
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
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) ∧
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r) :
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
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  obtain ⟨n₀, hn₀, h⟩ := hfull
  refine ⟨n₀, hn₀, fun n hn flow KΘ NΘ η hη => ?_⟩
  obtain ⟨C, N₁, hC, hCN⟩ := h n hn flow KΘ NΘ η hη
  exact ⟨C, N₁, hC, fun N hN blocks hdisj hvalid hΘ s hs u hu =>
    (hCN N hN blocks hdisj hvalid hΘ s hs u hu).2⟩


/-- The `Integrable` half of the frozen `lemma_sign` statement, with its exact
quantifier shape (the constant `C` is `1` and the threshold is
`max 1 (NΘ 1)`). -/
theorem lemma_sign_integrable_half {α T : ℝ} {f : ℝ → Phase → ℝ}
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
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) := by
  refine ⟨3, le_rfl, ?_⟩
  intro n hn flow KΘ NΘ η hη
  refine ⟨1, max 1 (NΘ 1), zero_le_one, ?_⟩
  intro N hN blocks hdisj hvalid hΘbound s hs u hu
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 (NΘ 1)) hN
  have hNΘ : NΘ 1 ≤ N := le_trans (le_max_right 1 (NΘ 1)) hN
  exact integrable_signProduct hα hf row hrow hχ n flow hN1 blocks hvalid
    KΘ NΘ hNΘ hΘbound hs u hu

end RieszChaos
