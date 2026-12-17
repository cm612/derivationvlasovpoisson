module

public import CoulombCutoff.Long.S5Paths.FarField
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# rev3 §5.2: connectivity at time zero (node B.5.3)

Realises L1605-1609: connect marks at phase distance at most `N^{-1/5}`; outside probability
`O_D(N^{-D})` each component has size bounded by `m_D`.  Indeed the probability of a prescribed
tree on `m` labels is bounded by `(C N^{-6/5})^{m-1}` by integration from the leaves, and there are
at most `N^m m^{m-2}` choices (Cayley, B.2.6).

Lean form: `initialGraph Z ρ` is the graph on `Fin N` with `i ~ j` iff `d(z_i, z_j) ≤ ρ`;
`initial_components_small`: for every `D` there are `m_D, C` with `initialLaw {max component size >
m_D} ≤ C N^{-D}` for all `N ≥ 2`; `tree_prob_le`: for a tree `T` on a finset `s` of labels the
`initialLaw`-measure of "all edges of `T` are short" is `≤ (C N^{-6/5})^{|s|-1}`.
Differs from the paper: the datum enters through `IsLongDatum` (the bounded phase density used in
the proof follows from `W ≲ ⟨v⟩^{-n}` and the Hölder clause); outer measure (D3).

Main declarations: `initialGraph`, `tree_prob_le`, `initial_components_small`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The graph on labels joining marks at phase distance at most `ρ` (rev3 L1605). -/
def initialGraph {N : ℕ} (Z : Config N) (ρ : ℝ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun i j => phaseDist (Z i) (Z j) ≤ ρ)

/-- A prescribed tree on `m` labels has probability `≤ (C N^{-6/5})^{m-1}` (rev3 L1607-1609;
B.5.3). -/
def TreeProbStatement : Prop :=
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ s : Finset (Fin N), ∀ T : SimpleGraph s, T.IsTree →
      initialLaw fin N {Z | ∀ a b, T.Adj a b → phaseDist (Z a) (Z b) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ))} ≤
        ENNReal.ofReal ((C * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (s.card - 1))

/-- rev3 L1607-1609 (B.5.3). Route: integration from the leaves. -/
theorem tree_prob_le : TreeProbStatement := by
  sorry

/-- **Time-zero components** (rev3 L1605-1609; B.5.3): outside probability `O_D(N^{-D})` every
component of `initialGraph Z₀ N^{-1/5}` has at most `m_D` members. -/
def InitialComponentsStatement : Prop :=
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ D : ℝ, 0 < D →
    ∃ mD : ℕ, ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      initialLaw fin N {Z₀ | ∃ i, mD <
          Set.ncard (SimpleGraph.ConnectedComponent.supp
            ((initialGraph Z₀ ((N : ℝ) ^ (-(1 / 5 : ℝ)))).connectedComponentMk i))} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1605-1609 (B.5.3). Route: `tree_prob_le` and Cayley's count (B.2.6). -/
theorem initial_components_small : InitialComponentsStatement := by
  sorry

end CoulombCutoff
