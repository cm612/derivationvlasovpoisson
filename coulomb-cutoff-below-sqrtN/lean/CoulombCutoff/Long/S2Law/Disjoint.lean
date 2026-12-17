module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S3Product.Disjoint
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Lemma 10 of rev3: disjoint tuples (`lem:disjoint`) and its corollary

Realises Lemma 10 of rev3 ("Disjoint tuples", `lem:disjoint`, L830-852; node B.2.4) and the
unnumbered corollary after it (R3.2.4a, L846-851): for `K_I ≥ 0` depending only on the variables
in an ordered tuple `I` of `r` distinct indices and weights `0 ≤ w_I ≤ 1` (possibly depending on
the whole configuration), `U = ∑_I w_I K_I`, `J = max_i ∑_{I ∋ i} w_I K_I`,
`B = E ∑_I K_I`: for all `n ≥ 1`, `u > 0`, `P(U ≥ u, 2 r n J ≤ u) ≤ (2B/u)^n`. This is the same
statement as rev4 `eq:disjoint` (A.S3.1, `disjoint_tuples_bound`); `disjoint_lemma` restates it
and is proved by that theorem.

The corollary is read as three claims:
* `disjoint_corollary` ("`B ≪ p` and `J ≪ 1` yield `U ≪ p` with parameter `A` where the incident
  bound holds, by `n = ⌈p⌉`", L846-848): scales `L = lScale N`, `p = pLong β κ N`;
* `disjoint_corollary_coinciding` ("if some indices coincide we use the lemma on the distinct
  indices after identification", L850-851): the same conclusion for the sum over all maps
  `I : Fin r → Fin N` (indices may coincide), the expectation hypothesis being on the whole sum
  (the classes of coincidence patterns are each dominated by it);
* `tree_incident_sum_le` ("for a product on a tree we bound the incident sum by summing from the
  leaves with each possible root", L848-849): a deterministic bound of the incident sum of a
  tree-shaped product of non-negative edge weights by `r ρ^{r-1}`, `ρ` a bound on all row and
  column sums (an extra claim made explicit; it is how `J ≪ 1` is checked in §3).

Differs from the paper (Q36): the weights are assumed measurable (as in A.S3.1); the condition
`2 r n J ≤ u` is written `∀ i, 2 r n (∑_{I ∋ i} w_I K_I) ≤ u` (no `max` over an empty index set);
`B` is a lower integral in `ℝ≥0∞`; `≪` is `≤ L^{-c}` with explicit `c > 0` chosen after the
hypothesised exponents and before `A`; `N ≥ N₀` depending on `A` and the exponents; the points are
i.i.d. from any probability measure.

Main declarations: `disjoint_lemma`, `disjoint_corollary`, `disjoint_corollary_coinciding`,
`tree_incident_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **Lemma 10 of rev3** (`lem:disjoint`, L830-845; B.2.4; = rev4 `eq:disjoint`, A.S3.1). -/
theorem disjoint_lemma {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N r : ℕ} (hr : 1 ≤ r)
    (Kf : (Fin r → Fin N) → (Fin r → α) → ℝ)
    (hKm : ∀ I, Measurable (Kf I)) (hK0 : ∀ I x, 0 ≤ Kf I x)
    (w : (Fin r → Fin N) → (Fin N → α) → ℝ) (hwm : ∀ I, Measurable (w I))
    (hw : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a))) ≤ u} ≤
      (2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u) ^ n := by
  sorry

/-- **Corollary of Lemma 10** (R3.2.4a, L846-848; B.2.4): `B ≪ p` and `J ≪ 1` give `U ≪ p` with
parameter `A`, on the event where the incident bound holds. For `1 ≤ r`, `β ∈ [1/2, 14/25]`,
`κ > 0`, `A ≥ 1` and exponents `c₁, c₂ > 0` there are `c₃ > 0` (independent of `A`) and `N₀` such
that for `N ≥ N₀`, if `B := ∑_I E K_I ≤ L^{-c₁} p` then the configurations with
`U ≥ L^{-c₃} p` and every incident sum `≤ L^{-c₂}` form a set of `μ^{⊗N}`-measure `≤ e^{-A p}`
(`n = ⌈p⌉`). -/
theorem disjoint_corollary {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {r : ℕ} (hr : 1 ≤ r) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
        (Kf : (Fin r → Fin N) → (Fin r → Phase) → ℝ)
        (_ : ∀ I, Measurable (Kf I)) (_ : ∀ I x, 0 ≤ Kf I x)
        (w : (Fin r → Fin N) → Config N → ℝ) (_ : ∀ I, Measurable (w I))
        (_ : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1),
        (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
            ∂Measure.pi (fun _ : Fin N => μ)) ≤
          ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) →
        ParamExceptionalAt A (pLong β κ N) N μ
          {Z | lScale N ^ (-c₃) * pLong β κ N ≤
              ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
            ∀ i : Fin N, ∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a)) ≤ lScale N ^ (-c₂)} := by
  sorry

/-- **Corollary, coinciding indices** (R3.2.4a, L850-851; B.2.4): the conclusion of
`disjoint_corollary` for the sum over all maps `I : Fin r → Fin N` (indices may coincide), the
hypothesis `B ≪ p` being on the whole sum `∑_I E K_I` and the incident sums being over all `I`
containing `i`. Proof: identify coinciding indices (finitely many patterns, each a tuple of
distinct indices) and apply the lemma to each. -/
theorem disjoint_corollary_coinciding {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 < κ) {r : ℕ} (hr : 1 ≤ r) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
        (Kf : (Fin r → Fin N) → (Fin r → Phase) → ℝ)
        (_ : ∀ I, Measurable (Kf I)) (_ : ∀ I x, 0 ≤ Kf I x)
        (w : (Fin r → Fin N) → Config N → ℝ) (_ : ∀ I, Measurable (w I))
        (_ : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1),
        (∑ I : Fin r → Fin N, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
            ∂Measure.pi (fun _ : Fin N => μ)) ≤
          ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) →
        ParamExceptionalAt A (pLong β κ N) N μ
          {Z | lScale N ^ (-c₃) * pLong β κ N ≤
              ∑ I : Fin r → Fin N, w I Z * Kf I (fun a => Z (I a)) ∧
            ∀ i : Fin N, ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a)) ≤ lScale N ^ (-c₂)} := by
  sorry

open Classical in
/-- **Incident sums on a tree** (R3.2.4a, L848-849; B.2.4): if `G` is a tree on `Fin r` and the
non-negative weights `k i j` have all row sums `∑_j k i j` and column sums `∑_j k j i` at most `ρ`,
then for the tree-shaped product `∏_{ab ∈ E(G), a < b} k (I a) (I b)` the incident sum over
injective tuples containing `i` is at most `r ρ^{r-1}` (sum from the leaves with each possible
root). -/
theorem tree_incident_sum_le {N r : ℕ} (G : SimpleGraph (Fin r)) (hG : G.IsTree)
    (k : Fin N → Fin N → ℝ) (hk : ∀ i j, 0 ≤ k i j) (ρ : ℝ)
    (hrow : ∀ i, ∑ j, k i j ≤ ρ) (hcol : ∀ i, ∑ j, k j i ≤ ρ) (i : Fin N) :
    ∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) ≤ r * ρ ^ (r - 1) := by
  sorry

end CoulombCutoff
