module

public import CoulombCutoff.Short.S3Product.Parameter
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 4, step (1): dyadic greedy removal (explicit rule)

Realises step (1) of the proof of Lemma 4 (`lem:omit`, rev4 L430-461; node A.S3.9; Q8, D8):
"at dyadic levels `N^{-3} ≤ u ≤ 1` remove groups of `k(u) := ⌈√D₀/u⌉` remaining neighbours of
any sampled centre with `H_ij ≥ u`, until none is possible".
Lean form (D8: the choice is an explicit function of the configuration): levels are
`u_m = 2^{1-m}` for `m < omitLevelCount N` (top level `2`, since `H ≤ 2`; the lowest level is
`≥ N^{-3}`); one step scans the pairs `(m, c)` in the fixed order (level first, then label) and
removes the `k(u_m)` smallest-label remaining neighbours `j ≠ c` of the first centre `c` having at
least `k(u_m)` of them with `H(z_c, z_j) ≥ u_m`; the centre may itself be removed or retained.
`omitGreedy` iterates `N` steps (each non-trivial step removes at least one label, so the
process is stable after `N` steps; `omitGreedy_stable`). `omitGood` (the set `𝒢` of the lemma)
additionally drops the retained labels whose full row sum exceeds `D₀` (step (5)).
Differs from the paper: the order of removal is fixed (the paper leaves it implicit);
levels extend to `2` (D8, `H ≤ 2`).

Main declarations: `omitLevel`, `omitLevelCount`, `omitGroupSize`, `omitStep`, `omitGreedy`,
`omitGood`, `IsOmitConfig`, `omitGreedy_stable`, `omitGreedy_spec`, `measurable_omitGreedy`.
-/

@[expose] public section

namespace CoulombCutoff

open Classical

/-- The dyadic level `u_m = 2^{1-m}` (A.S3.9). -/
noncomputable def omitLevel (m : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ m

/-- The number of levels: `m < omitLevelCount N`, so that `N^{-3} ≤ u_m ≤ 2` (A.S3.9). -/
def omitLevelCount (N : ℕ) : ℕ := Nat.log 2 (N ^ 3) + 2

/-- The group size `k(u) = ⌈√D₀ / u⌉` at level `u` (rev4 L433; A.S3.9). -/
noncomputable def omitGroupSize (D₀ u : ℝ) : ℕ := ⌈Real.sqrt D₀ / u⌉₊

/-- The remaining neighbours of centre `c` at level `m` (those `j ∉ R`, `j ≠ c`, `H_cj ≥ u_m`),
in increasing label order (A.S3.9). -/
noncomputable def omitNeighbours {N : ℕ} (H : Phase → Phase → ℝ) (Z : Config N)
    (R : Finset (Fin N)) (m : ℕ) (c : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun j => decide (j ∉ R ∧ j ≠ c ∧ omitLevel m ≤ H (Z c) (Z j)))

/-- One removal step (A.S3.9): the first pair `(m, c)` (levels first, then labels) with at least
`k(u_m)` remaining neighbours loses its `k(u_m)` smallest-label ones; no such pair: `R` is kept. -/
noncomputable def omitStep {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N)
    (R : Finset (Fin N)) : Finset (Fin N) :=
  match ((List.range (omitLevelCount N)).flatMap
      (fun m => (List.finRange N).map (fun c => (m, c)))).find?
      (fun mc => decide (omitGroupSize D₀ (omitLevel mc.1) ≤
        (omitNeighbours H Z R mc.1 mc.2).length)) with
  | none => R
  | some mc => R ∪ ((omitNeighbours H Z R mc.1 mc.2).take
      (omitGroupSize D₀ (omitLevel mc.1))).toFinset

/-- The removed set of the greedy rule: `N` steps from `∅` (A.S3.9; D8). -/
noncomputable def omitGreedy {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N) :
    Finset (Fin N) :=
  (omitStep H D₀ Z)^[N] ∅

/-- The retained set `𝒢` of Lemma 4: not removed, and full row sum (diagonal omitted) `≤ D₀`
(steps (1) and (5); A.S3.9, A.S3.13). -/
noncomputable def omitGood {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N) :
    Finset (Fin N) :=
  Finset.univ.filter (fun i => i ∉ omitGreedy H D₀ Z ∧
    ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D₀)

/-- A configuration of `l` disjoint groups at prescribed levels `m a`, with centres `c a`, as in
the union bound of the proof: groups pairwise disjoint, of size `k(u_{m a})`, not containing their
centre, all `H(z_{c a}, z_j) ≥ u_{m a}` (A.S3.9, A.S3.10). -/
def IsOmitConfig {N : ℕ} (H : Phase → Phase → ℝ) (D₀ : ℝ) (Z : Config N) (l : ℕ)
    (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)) : Prop :=
  (∀ a, m a < omitLevelCount N) ∧
  (∀ a b, a ≠ b → Disjoint (g a) (g b)) ∧
  (∀ a, (g a).card = omitGroupSize D₀ (omitLevel (m a))) ∧
  (∀ a, ∀ j ∈ g a, j ≠ c a ∧ omitLevel (m a) ≤ H (Z (c a)) (Z j))

/-- The greedy rule is stable after `N` steps (needs `D₀ > 0`: groups are non-empty). -/
theorem omitGreedy_stable {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N) :
    omitStep H D₀ Z (omitGreedy H D₀ Z) = omitGreedy H D₀ Z := by
  sorry

/-- Maximality: after the greedy rule no centre has `k(u_m)` remaining neighbours at any level
(rev4 "until none is possible"; A.S3.9). -/
theorem omitGreedy_maximal {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N)
    (m : ℕ) (hm : m < omitLevelCount N) (c : Fin N) :
    (Finset.univ.filter (fun j => j ∉ omitGreedy H D₀ Z ∧ j ≠ c ∧
        omitLevel m ≤ H (Z c) (Z j))).card < omitGroupSize D₀ (omitLevel m) := by
  sorry

/-- Structure of the removed set: a union of `l` disjoint groups as in `IsOmitConfig`
(A.S3.9, the combinatorial input to the union bound A.S3.10). -/
theorem omitGreedy_spec {N : ℕ} (H : Phase → Phase → ℝ) {D₀ : ℝ} (hD : 0 < D₀) (Z : Config N) :
    ∃ (l : ℕ) (c : Fin l → Fin N) (m : Fin l → ℕ) (g : Fin l → Finset (Fin N)),
      IsOmitConfig H D₀ Z l c m g ∧ omitGreedy H D₀ Z = Finset.univ.biUnion g := by
  sorry

/-- Measurable choice (D3, D8): `Z ↦ omitGreedy H D₀ Z` is measurable for measurable `H`. -/
theorem measurable_omitGreedy {N : ℕ} (H : Phase → Phase → ℝ)
    (hH : Measurable (Function.uncurry H)) (D₀ : ℝ) :
    Measurable (fun Z : Config N => omitGreedy H D₀ Z) := by
  sorry

end CoulombCutoff
