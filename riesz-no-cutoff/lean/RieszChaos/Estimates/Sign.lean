module

public import RieszChaos.Estimates.SignFacts
public import RieszChaos.ProofsB.SignCore.SgmClosed

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos

/-! ## Lemma 9 -/

/-- Lemma 9 (`lem:sign`) of `Coulomb-subcritical-rev1.tex`, TeX 1707–1724,
formulated with the explicit recursive prediction of Section 4 and at fixed
particle number `N`.

The update threshold `n₀ ≥ 3` and the analytic threshold `N₁` in `N` are
independent. Integrability is required only after `N₁`. The constant `C` is
chosen after the multiplier-bound functions but before the blocks, time and
offsets, so it depends only on those bounds and not on any particular block
family or its time-dependent multipliers. -/
theorem lemma_sign {α T : ℝ} {f : ℝ → Phase → ℝ}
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
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) ∧
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  exact ProofsB.sgf_lemma_sign' ProofsB.cut_signed_all hα hf row hrow hd χ hχ r hr

end RieszChaos
