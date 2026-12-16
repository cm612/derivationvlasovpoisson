module

public import CoulombCutoff.Short.S3Product.OmitGreedy
public import CoulombCutoff.Infra.Probability.Bernstein

/-!
# Lemma 4, step (2): the union bound

Realises step (2) of the proof of Lemma 4 (rev4 L436-448; node A.S3.10): for `l` disjoint groups
at prescribed levels `u_a`, with `k_a = k(u_a)`, the probability that such a configuration exists is at
most `N^{O(l)} ∏_a (e N π_a / k_a)^{k_a}`, `π_a := min(1, C log^C N /(N u_a))`.
The paper's reason: choose the centres and the groups, then condition on the centres; at most `l`
neighbours are themselves centres (cost `N^{O(l)}`); a neighbour `j` of `c` has `H(z_c, z_j) ≥ u`
with probability `≤ π` by Markov from `N sup_z ∫ H ≤ Λ`.
Lean form: `Λ` is the hypothesis constant (`N sup_z ∫ H(z,·) dμ ≤ Λ`, the paper's `C log^C N`),
`π_a = min 1 (Λ/(N u_a))`; `N^{O(l)}` is `N^{C₀ l}` with `C₀` an absolute constant (it does not
depend on `N, l, Λ ≥ 1`, `μ`, `H`), which is what the paper's argument gives. The event is
over the existence of centres and groups (`IsOmitConfig`).

Main declarations: `omit_union_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 4, step (2) (A.S3.10; Q8).** There is an absolute `C₀` such that for all `N ≥ 2`,
probability `μ`, symmetric-or-not measurable `H : Phase → Phase → ℝ` with `0 ≤ H ≤ 2` and
`N ∫ H(z, ·) dμ ≤ Λ` for all `z` (`Λ ≥ 1`), every `D₀ > 0`, `l` and levels `m : Fin l → ℕ`,
the probability that `l` disjoint groups at levels `m` exist is at most
`N^{C₀ l} ∏_a (e N π_a / k_a)^{k_a}`. -/
theorem omit_union_bound :
    ∃ C₀ : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (μ : Measure Phase), IsProbabilityMeasure μ →
      ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) → ∀ D₀ : ℝ, 0 < D₀ →
      ∀ (l : ℕ) (m : Fin l → ℕ), (∀ a, m a < omitLevelCount N) →
        Measure.pi (fun _ : Fin N => μ)
          {Z | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
              IsOmitConfig H D₀ Z l c m g} ≤
          ENNReal.ofReal ((N : ℝ) ^ (C₀ * l) *
            ∏ a, (Real.exp 1 * N * min 1 (Λ / (N * omitLevel (m a))) /
              omitGroupSize D₀ (omitLevel (m a))) ^ omitGroupSize D₀ (omitLevel (m a))) := by
  sorry

end CoulombCutoff
