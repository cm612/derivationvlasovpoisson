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


/-- `L = N^{1/42}` is eventually above any threshold raised to any positive power. -/
theorem disj_lScale_large {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ lScale N ^ c := by
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (c / 42)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop M)
  refine ⟨N₀, fun N hN => ?_⟩
  have : lScale N ^ c = (N : ℝ) ^ (c / 42) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; ring
  rw [this]; exact hN₀ N hN

/-- `a = aExp β κ > 0` for `β ≥ 1/2`. -/
theorem disj_aExp_pos {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) : 0 < aExp β κ := by
  unfold aExp aZero aStar yExp
  have h1 : (42 + 4 * (42 * β - 21)) / 11 ≤ max ((42 + 4 * (42 * β - 21)) / 11)
      ((29 * (42 * β - 21) - 21) / 10) := le_max_left _ _
  linarith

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
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u) ^ n :=
  disjoint_tuples_bound μ hr Kf hKm hK0 w hwm hw n hn u hu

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
  set c₃ : ℝ := min c₁ c₂ / 2 with hc₃def
  have hm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hc₃ : 0 < c₃ := by positivity
  have hc₃1 : c₃ ≤ c₁ / 2 := by have := min_le_left c₁ c₂; rw [hc₃def]; linarith
  have hc₃2 : c₃ ≤ c₂ / 2 := by have := min_le_right c₁ c₂; rw [hc₃def]; linarith
  refine ⟨c₃, hc₃, fun A hA => ?_⟩
  have ha := disj_aExp_pos hβ.1 hκ
  obtain ⟨N₁, h1⟩ := disj_lScale_large ha 1
  obtain ⟨N₂, h2⟩ := disj_lScale_large (c := c₂ - c₃) (by linarith) (4 * r)
  obtain ⟨N₃, h3⟩ := disj_lScale_large (c := c₁ - c₃) (by linarith) (2 * Real.exp A)
  obtain ⟨N₄, h4⟩ := disj_lScale_large (c := (1 / 1000 : ℝ)) (by norm_num) 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN μ _ Kf hKm hK0 w hwm hw hB => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set L := lScale N with hL
  have hL1 : 1 ≤ L := by
    have := h4 N hN4
    rw [← hL] at this
    by_contra h
    push Not at h
    have h0 : 0 ≤ L := by
      rw [hL]; unfold lScale; positivity
    have := Real.rpow_lt_one h0 h (by norm_num : (0:ℝ) < 1 / 1000)
    linarith
  have hL0 : 0 < L := by linarith
  set p := pLong β κ N with hp
  have hp1 : 1 ≤ p := by have := h1 N hN1; exact this
  set n : ℕ := ⌈p⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.ceil_pos.2 (by linarith)
  have hpn : p ≤ n := Nat.le_ceil p
  have hnp : (n : ℝ) ≤ 2 * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ p by linarith); linarith
  set u : ℝ := L ^ (-c₃) * p with hu
  have hu0 : 0 < u := by positivity
  unfold ParamExceptionalAt
  refine le_trans (measure_mono ?_)
    (le_trans (disjoint_tuples_bound μ hr Kf hKm hK0 w hwm hw n hn1 u hu0) ?_)
  · rintro Z ⟨hZ1, hZ2⟩
    refine ⟨hZ1, fun i => ?_⟩
    have hJ := hZ2 i
    have h2' := h2 N hN2
    rw [← hL] at h2'
    have hLc : L ^ (-c₂) * (4 * r) ≤ L ^ (-c₃) := by
      have e : L ^ (-c₃) = L ^ (-c₂) * L ^ (c₂ - c₃) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h2' (by positivity)
    have hnn : (0:ℝ) ≤ 2 * r * n := by positivity
    calc 2 * (r : ℝ) * n * (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a)))
        ≤ 2 * r * n * L ^ (-c₂) := mul_le_mul_of_nonneg_left hJ hnn
      _ ≤ 2 * r * (2 * p) * L ^ (-c₂) := by
          gcongr
      _ = (L ^ (-c₂) * (4 * r)) * p := by ring
      _ ≤ L ^ (-c₃) * p := by gcongr
  · have hq : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u ≤
        ENNReal.ofReal (Real.exp (-A)) := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hu0)) (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hB' : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) ≤ ENNReal.ofReal (2 * (L ^ (-c₁) * p)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hB 2
      refine hB'.trans (ENNReal.ofReal_le_ofReal ?_)
      have h3' := h3 N hN3
      rw [← hL] at h3'
      have e1 : L ^ (-c₁) = L ^ (-c₃) * (L ^ (c₁ - c₃))⁻¹ := by
        rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; congr 1; ring
      have hs : 0 < L ^ (c₁ - c₃) := Real.rpow_pos_of_pos hL0 _
      have h3'' : 2 * Real.exp A ≤ L ^ (c₁ - c₃) := h3'
      have hinv : 2 * (L ^ (c₁ - c₃))⁻¹ ≤ Real.exp (-A) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hs (Real.exp_pos A)]
        nlinarith [Real.exp_pos A]
      calc 2 * (L ^ (-c₁) * p) = (2 * (L ^ (c₁ - c₃))⁻¹) * (L ^ (-c₃) * p) := by rw [e1]; ring
        _ ≤ Real.exp (-A) * (L ^ (-c₃) * p) := by gcongr
    calc _ ≤ (ENNReal.ofReal (Real.exp (-A))) ^ n := pow_le_pow_left₀ (zero_le) hq n
      _ = ENNReal.ofReal (Real.exp (-A) ^ n) := (ENNReal.ofReal_pow (Real.exp_pos _).le n).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_natCast_mul]
          apply Real.exp_le_exp.2
          nlinarith


/-- **Corollary, coinciding indices** (R3.2.4a, L850-851; B.2.4): the conclusion of
`disjoint_corollary` for the sum over all maps `I : Fin r → Fin N` (indices may coincide), the
hypothesis `B ≪ p` being on the whole sum `∑_I E K_I` and the incident sums being over all `I`
containing `i`. Proof: identify coinciding indices (finitely many patterns, each a tuple of
distinct indices) and apply the lemma to each.

SORRY LEAF, risk M (reindexing, no new analysis). Informal proof: each `I : Fin r → Fin N` is
uniquely `J ∘ π` with `π : Fin r → Fin s` the canonical surjection of its coincidence pattern
(`s ≤ r`; at most `r^r` patterns) and `J : Fin s → Fin N` injective. For a pattern `π` apply
`disjoint_corollary` (with `r := s`, `K'_J(y) = K_{J∘π}(y ∘ π)`, `w'_J = w_{J∘π}`), with `c₃`
the minimum over `s ≤ r` of the constants, halved, and `A' = A + r log r` so that the union over
patterns costs `r^r e^{-A' p} ≤ e^{-A p}`. If the full sum is `≥ L^{-c₃} p` some pattern sum is
`≥ L^{-c₃} p / r^r ≥ L^{-c₃'} p`; the incident sums of a pattern are bounded by the full incident
sums, and the expectation of the pattern sum is bounded by the full one. -/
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
root).

SORRY LEAF, risk M (leaf-removal induction on trees). Informal proof: drop injectivity (all terms
are `≥ 0`) and split on which position `a` carries `i`; it suffices that for every `a` and `i`,
`∑_{I : Fin r → Fin N, I a = i} ∏_{edges} k ≤ ρ^{r-1}`. Induct on `r`: a tree with `r ≥ 2`
vertices has a leaf `ℓ` (`IsTree.exists_vert_degree_one_of_nontrivial`) with unique neighbour `b`,
and the tree minus `ℓ` stays a tree (`Connected.induce_compl_singleton_of_degree_eq_one`). If
`ℓ ≠ a`, sum first over `I ℓ`: the factor is `k (I ℓ) (I b)` or `k (I b) (I ℓ)` and sums to `≤ ρ`
by the column / row hypothesis, uniformly in `I b`; apply induction to the rest. If `ℓ = a` is the
only leaf choice, sum over `I b` instead: the factor `k i (I b)` or `k (I b) i` sums to `≤ ρ`
against the uniform bound `ρ^{r-2}` for the tree rooted at `b`. -/
theorem tree_incident_sum_le {N r : ℕ} (G : SimpleGraph (Fin r)) (hG : G.IsTree)
    (k : Fin N → Fin N → ℝ) (hk : ∀ i j, 0 ≤ k i j) (ρ : ℝ)
    (hrow : ∀ i, ∑ j, k i j ≤ ρ) (hcol : ∀ i, ∑ j, k j i ≤ ρ) (i : Fin N) :
    ∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) ≤ r * ρ ^ (r - 1) := by
  sorry

end CoulombCutoff
