module

public import CoulombCutoff.Short.S3Product.OmitGreedy

/-!
# Lemma 4, step (5): remaining rows, symmetry

Realises step (5) of the proof of Lemma 4 (rev4 L452-460; node A.S3.13): "all rows towards the
remaining points are now `O(√D₀ log N)`. By symmetry the omitted points contribute in total at most
`O(p √D₀ log N)` to the remaining rows. Omitting also the centres among these with full sum larger
than `D₀` proves the lemma."
Lean form: a deterministic statement about every configuration `Z` and every symmetric
`H` with `0 ≤ H ≤ 2` (the probability enters only through `|R| < p`, A.S3.12), for
`N ≥ N₀`, `D₀ = N^{1/200}`: with `R = omitGreedy H D₀ Z` and `𝒢 = omitGood H D₀ Z`,
(i) rows towards the retained points: `∑_{j∉R, j≠c} H_cj ≤ C √D₀ log N` for every label `c`;
(ii) `|𝒢ᶜ| ≤ C' |R|` (so `O(p)` omitted labels when `|R| < p`);
(iii) the two conclusions of Lemma 4: `max_i ∑_{j∈𝒢, j≠i} H_ij ≤ D₀`, and
`max_{i∈𝒢} ∑_{j≠i} H_ij ≤ D₀`.

Main declarations: `omit_rows_le`, `omit_good_card_le`, `omit_good_rows_le`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Rows towards the retained points (A.S3.13 (i)): from maximality of the greedy rule
(`omitGreedy_maximal`), at most `k(u) - 1 ≤ √D₀/u` neighbours at each of the `O(log N)` levels,
and the labels below the lowest level contribute `≤ 2 N^{-2}`. -/
theorem omit_rows_le : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ D₀ : ℝ, 1 ≤ D₀ → ∀ Z : Config N, ∀ c : Fin N,
      ∑ j ∈ (Finset.univ \ omitGreedy H D₀ Z).erase c, H (Z c) (Z j) ≤
        C * Real.sqrt D₀ * Real.log N := by
  sorry

/-- Number of omitted labels (A.S3.13 (ii)): by symmetry `∑_{i∉R}∑_{j∈R} H_ij ≤ |R|·C√D₀ log N`,
so at most `2|R| C √D₀ log N / D₀ ≤ |R|` retained labels have row sum `> D₀`, for `D₀ = N^{1/200}`
and `N ≥ N₀`; hence `|𝒢ᶜ| ≤ C' |R|`. -/
theorem omit_good_card_le : ∃ C' : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', H z z' = H z' z) → (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Z : Config N,
      (((omitGood H (D0Scale N) Z)ᶜ.card : ℕ) : ℝ) ≤ C' * (omitGreedy H (D0Scale N) Z).card := by
  sorry

/-- The two conclusions of Lemma 4 (A.S3.13 (iii)): `∀ i, ∑_{j∈𝒢, j≠i} H_ij ≤ D₀` and
`∀ i ∈ 𝒢, ∑_{j≠i} H_ij ≤ D₀`, for `N ≥ N₀`. -/
theorem omit_good_rows_le : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Z : Config N,
      (∀ i, ∑ j ∈ (omitGood H (D0Scale N) Z).erase i, H (Z i) (Z j) ≤ D0Scale N) ∧
      (∀ i ∈ omitGood H (D0Scale N) Z, ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D0Scale N) := by
  sorry

end CoulombCutoff
