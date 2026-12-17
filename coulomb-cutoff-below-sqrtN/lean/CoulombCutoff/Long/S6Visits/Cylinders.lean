module

public import CoulombCutoff.Long.S6Visits.Parameters
public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Long.S2Law.Conventions

/-!
# Cylinder tests and absence of repetition (rev3 §6.1)

Realises the geometric comparison of the proof of Theorem 3 (rev3 L2046-2087; node B.6.3,
R3.6.3): the number `C_I` of encounters in a closed interval `I = [a, b]` of length at most `2 h₀`
is squeezed between two sums of cylinder indicators evaluated on the actual configuration at the
starts of the subintervals of length `H`.

Definitions (all on actual phase-space points; `y = x - x'`, `u = v - v'`):
* `cylS z z' = s_* = -y·u/|u|²`, `cylB C₂ H η ε u = b(u) = C₂ (H η + ε η/|u|)/|u|`;
* `cylinderTest σ C₁ C₂ H η ε l z z'`: `|u| ≥ C₁ η`, `|y + s_* u| ≤ ε + σ C₂ H η` and
  `-σ b(u) ≤ s_* ≤ l + σ b(u)`. `σ = 1` is the upper test ("enlarged", "`ε + C₂Hη`"), `σ = -1` the
  lower test ("shortened", "`ε - C₂Hη`", an empty set when `l < 2 b(u)`: "allowing an empty
  interval");
* `endpointTest ε`: `|y| ≤ ε` ("the two tests of distance `≤ ε` at the endpoints of `I`");
* `slowTest C₁ C₃ η ε`: `|y| ≤ C₃ ε`, `|u| < C₁ η` ("the test `|y| ≤ Cε`, `|u| < C₁η` at each
  start");
* `pairTestCount P Z`: the number of pairs `i < j` with `P (Z i) (Z j)`;
* `partitionStart a H k = a + kH`, `partitionLen a b H k = min(H, b - a - kH)`, `K = ⌈(b-a)/H⌉₊`:
  `I` is divided into intervals of length `H`, "shortening the last".

`cylinder_tests`: on the event of `eq:max` (with any constant `C_*`), for `N` large, all closed `I`
of length at most `2 h₀` and the partition of `I`:
`∑_k #(lower tests at t_k) ≤ C_I ≤ ∑_k #(upper tests) + #(endpoint tests at a and b) +
∑_k #(slow tests)`; the left inequality is "each lower test gives an actual visit at its predicted
time ... no repetition" (a pair is counted by at most one lower test, so the sum is at most `C_I`).

Reading of the printed constants: `h₀` depends only on a bound `G` for `‖∇E‖_∞` (chosen before
everything else, as in `VisitsStatement`); `C₁, C₂, C₃` ("`C₁` large", "`C₂` large", "`C`" of the
slow test) and the threshold `N₀` depend on the data and on the constant `C_*` of `eq:max`
(the paper's `O_D`), and are chosen before the solution, `N`, `K_ε`, `Φ` ("all constants in this
argument can be chosen before testing the product measures"). The statement is deterministic on
the event `eq:max`; the probability enters only through `eq:max`.

Differs from the paper: "`N` large" is an explicit threshold `N₀`; the paper's "velocity varies by
`O_D(η)` on this interval" and similar are not separate claims but consequences used inside the
proof of this comparison.

Main declarations: `cylS`, `cylB`, `cylinderTest`, `endpointTest`, `slowTest`, `pairTestCount`,
`partitionStart`, `partitionLen`, `cylinder_tests`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `s_* = -y·u/|u|²`, `y = x - x'`, `u = v - v'` (rev3 L2056; B.6.3). -/
noncomputable def cylS (z z' : Phase) : ℝ :=
  -inner ℝ (z.1 - z'.1) (z.2 - z'.2) / ‖z.2 - z'.2‖ ^ 2

/-- `b(u) = C₂ (H η + ε η/|u|)/|u|` (rev3 L2057; B.6.3). -/
noncomputable def cylB (C₂ H η ε : ℝ) (u : Pos) : ℝ :=
  C₂ * (H * η + ε * η / ‖u‖) / ‖u‖

/-- The cylinder test of rev3 L2058-2062 (B.6.3); `σ = 1` upper, `σ = -1` lower; `l` is the length
of the subinterval. -/
def cylinderTest (σ C₁ C₂ H η ε l : ℝ) (z z' : Phase) : Prop :=
  C₁ * η ≤ ‖z.2 - z'.2‖ ∧
  ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ε + σ * (C₂ * H * η) ∧
  -(σ * cylB C₂ H η ε (z.2 - z'.2)) ≤ cylS z z' ∧
  cylS z z' ≤ l + σ * cylB C₂ H η ε (z.2 - z'.2)

/-- The endpoint test `|y| ≤ ε` (rev3 L2064-2065; B.6.3). -/
def endpointTest (ε : ℝ) (z z' : Phase) : Prop := ‖z.1 - z'.1‖ ≤ ε

/-- The slow test `|y| ≤ C₃ ε`, `|u| < C₁ η` (rev3 L2065-2066; B.6.3). -/
def slowTest (C₁ C₃ η ε : ℝ) (z z' : Phase) : Prop :=
  ‖z.1 - z'.1‖ ≤ C₃ * ε ∧ ‖z.2 - z'.2‖ < C₁ * η

/-- The number of pairs `i < j` of a configuration satisfying a two-point test (B.6.3). -/
noncomputable def pairTestCount {N : ℕ} (P : Phase → Phase → Prop) (Z : Config N) : ℕ :=
  Set.ncard {p : Fin N × Fin N | p.1 < p.2 ∧ P (Z p.1) (Z p.2)}

/-- The start `a + kH` of the `k`-th subinterval (rev3 L2047-2049; B.6.3). -/
def partitionStart (a H : ℝ) (k : ℕ) : ℝ := a + k * H

/-- The length `min(H, b - a - kH)` of the `k`-th subinterval, "shortening the last" (B.6.3). -/
def partitionLen (a b H : ℝ) (k : ℕ) : ℝ := min H (b - (a + k * H))

/-- **Cylinder tests and no repetition** (rev3 L2046-2087, R3.6.3; B.6.3); see the module
docstring for the reading of the quantifiers. -/
theorem cylinder_tests :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000),
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ Cstar : ℝ,
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
    ∀ N : ℕ, 2 ≤ N → N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ Z₀ : Config N,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cstar * etaScale β N) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      (∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairTestCount (cylinderTest (-1) C₁ C₂ (visitStep β κ N) (etaScale β N)
            (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀) ≤
        pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀) ∧
      (pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ ≤
        (∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairTestCount (cylinderTest 1 C₁ C₂ (visitStep β κ N) (etaScale β N)
            (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀)) +
        pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) +
        pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) +
        ∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀)) := by
  sorry

end CoulombCutoff
