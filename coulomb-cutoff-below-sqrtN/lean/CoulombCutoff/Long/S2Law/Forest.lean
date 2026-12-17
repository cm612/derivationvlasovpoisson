module

public import CoulombCutoff.Long.S2Law.Cayley
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lemma 11 of rev3: partners (`lem:forest`)

Realises Lemma 11 of rev3 ("Partners", `lem:forest`, L854-875; node B.2.5): let a set have
probability at most `b`, and a symmetric relation have conditional probability at most `π` given
either mark. Assume `Nπ ≪ 1` and `N² b π ≪ u`. The probability that at least `u` marks in the set
have a distinct partner in the relation is at most `e^{-c u log N}` for `u ≥ 1` and `N` large.
Route: the spanning forest count of B.2.6 (`card_forests_le`), L861-872.

Reading of the printed statement (Q37, D14):
* the marks `Z 1, …, Z N` are i.i.d. from a probability measure `μ` on `ℝ⁶`; the set is a
  measurable `S` with `μ S ≤ b`; the relation is a measurable symmetric `Rel` with
  `μ {z' | Rel z z'} ≤ π` for every `z` ("conditional probability given either mark");
* "`≪`" is `≤ N^{-c₁}` (resp. `≤ N^{-c₂} u`) for fixed exponents `c₁, c₂ > 0`; the constant `c`
  of the conclusion and `N₀` depend on `c₁, c₂` only (not on `μ, S, Rel, b, π, u`);
* `forest_lemma` (the reading D14 of "distinct partner"): the event is that there are `M ⊆ Fin N`
  with `|M| ≥ u` and `Z i ∈ S` for `i ∈ M`, and a map `p` which is injective on `M`, with
  `p i ∉ M`, such that `Rel (Z i) (Z (p i))` for every `i ∈ M` (partners pairwise distinct and
  different from the marks);
* `forest_lemma_general` (extra claim, the reading the proof actually supports): the number of
  `i` with `Z i ∈ S` and some `j ≠ i` with `Rel (Z i) (Z j)` is at least `u`; its event contains
  that of `forest_lemma`.
Differs from the paper: the bound is on the outer measure (D3); `u` is real, "at least `u` marks"
means at least `⌈u⌉`.

Main declarations: `forest_lemma`, `forest_lemma_general`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

open Classical in
/-- **Lemma 11, general partners** (extra claim; B.2.5): the same bound for the event that at
least `u` indices `i` have `Z i ∈ S` and some partner `j ≠ i` with `Rel (Z i) (Z j)` (partners may
coincide with each other or with other marks). -/
theorem forest_lemma_general {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (S : Set Phase) (Rel : Phase → Phase → Prop), MeasurableSet S →
      MeasurableSet {q : Phase × Phase | Rel q.1 q.2} → (∀ z z', Rel z z' ↔ Rel z' z) →
      ∀ b π u : ℝ, 0 ≤ b → 0 ≤ π → 1 ≤ u → μ S ≤ ENNReal.ofReal b →
      (∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π) →
      (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) → (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * u →
        Measure.pi (fun _ : Fin N => μ)
            {Z | u ≤ ((Finset.univ.filter (fun i : Fin N =>
              Z i ∈ S ∧ ∃ j, j ≠ i ∧ Rel (Z i) (Z j))).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c * u * Real.log N))) := by
  /- SORRY LEAF, risk H (decomposition, informal).
  Paper proof (L861-872).  Put `m = ⌈u⌉`.  On the event there are `m` indices with a partner;
  by pruning one gets a set `U ⊆ Fin N`, `|U| = v ∈ [m, 2m]`, a root set `R ⊆ U ∩ S`
  with `|R| = k ≤ v/2`, and a parent map `q : U ∖ R → U` without cycles (a spanning forest)
  with `Rel (Z i) (Z (q i))` for all `i ∈ U ∖ R` [leaf A, risk M, deterministic].
  For a fixed `(U, R, q)` the probability is `≤ b^k π^{v-k}` (peel off a vertex that is no
  parent, integrate its mark out against the product measure, using `μ {Rel z ·} ≤ π`,
  `μ S ≤ b`) [leaf B, risk M]. The number of `(U, R, q)` is at most
  `C(N, v) C(v, k) v^{v-k}` (`card_forests_le` counts the parent choices, here used only as the
  trivial count of maps) [leaf C, risk L].  Summing, with `Nπ ≤ N^{-c₁}`,
  `N² b π ≤ N^{-c₂} u`: the sum over `v, k` of `N^v (Nπ)^{v-k} (N b)^k`-type terms (each root costs
  `N b`, each non-root `N π`, using `N² b π ≤ N^{-c₂} u` to pair roots with partners) is
  `≤ e^{-c u log N}` for large `N` [leaf D, risk H: the real-variable estimate over `v, k`]. -/
  sorry

/-- **Lemma 11 of rev3** (`lem:forest`, L854-872; B.2.5; reading D14, Q37). -/
theorem forest_lemma {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (S : Set Phase) (Rel : Phase → Phase → Prop), MeasurableSet S →
      MeasurableSet {q : Phase × Phase | Rel q.1 q.2} → (∀ z z', Rel z z' ↔ Rel z' z) →
      ∀ b π u : ℝ, 0 ≤ b → 0 ≤ π → 1 ≤ u → μ S ≤ ENNReal.ofReal b →
      (∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π) →
      (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) → (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * u →
        Measure.pi (fun _ : Fin N => μ)
            {Z | ∃ M : Finset (Fin N), u ≤ M.card ∧ (∀ i ∈ M, Z i ∈ S) ∧
              ∃ p : Fin N → Fin N, Set.InjOn p ↑M ∧ (∀ i ∈ M, p i ∉ M ∧ Rel (Z i) (Z (p i)))} ≤
          ENNReal.ofReal (Real.exp (-(c * u * Real.log N))) := by
  obtain ⟨c, hc, N₀, h⟩ := forest_lemma_general hc₁ hc₂
  refine ⟨c, hc, N₀, fun N hN μ _ S Rel hS hRel hsymm b π u hb hπ hu hμS hμR hNπ hN2 => ?_⟩
  refine le_trans (measure_mono ?_) (h N hN μ S Rel hS hRel hsymm b π u hb hπ hu hμS hμR hNπ hN2)
  rintro Z ⟨M, hM, hMS, p, hinj, hp⟩
  classical
  show u ≤ ((Finset.univ.filter (fun i : Fin N => Z i ∈ S ∧ ∃ j, j ≠ i ∧ Rel (Z i) (Z j))).card : ℝ)
  refine hM.trans ?_
  exact_mod_cast Finset.card_le_card (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hMS i hi, p i, fun h => (hp i hi).1 (by rw [h]; exact hi), (hp i hi).2⟩)

end CoulombCutoff
