module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open scoped Classical in
/-- The end points of the edges of `G`. -/
noncomputable def sgwVerts {V : Type*} [Fintype V] (G : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ G, v ∈ e

/-- Two vertices are joined by edges of `G`. -/
def SgwJoin {V : Type*} (G : Finset (Sym2 V)) (a b : V) : Prop :=
  (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).Reachable a b

/-- A connected set of edges without loops. -/
def SgwConn {V : Type*} [Fintype V] (G : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ G, ¬ e.IsDiag) ∧ ∀ a ∈ sgwVerts G, ∀ b ∈ sgwVerts G, SgwJoin G a b

open scoped Classical in
/-- Sum over the connected sets of at most `m` edges which touch all the points of `A`. -/
noncomputable def sgwAn {V : Type*} [Fintype V] (ω : Sym2 V → ℝ) (m : ℕ) (A : Finset V) : ℝ :=
  if A.card ≤ 1 then 1 else
    ∑ G : Finset (Sym2 V), if G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0

/-- Edge weights: between 0 and 1, with row sums at most `ρ`. -/
structure SgwEdge {V : Type*} [Fintype V] [DecidableEq V] (ω : Sym2 V → ℝ) (ρ : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ ω e
  le_one : ∀ e, ω e ≤ 1
  row : ∀ p, ∑ q ∈ Finset.univ.erase p, ω s(p, q) ≤ ρ

/-- The weight of a set of blocks; the vertices are the blocks and the other labels. -/
noncomputable def sgwBlock {ι L : Type*} [Fintype ι] [Fintype L] (ω : Sym2 (ι ⊕ L) → ℝ)
    (m : ℕ) (E : Finset ι) : ℝ := sgwAn ω m (E.map Function.Embedding.inl)

/-- Forests with at most `K` edges which join the blocks of each part of `Q` with at least two
elements; every tree touches such a part. -/
def SgwForest {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    (Q : Finpartition (Finset.univ : Finset ι)) (K : ℕ) (T : Finset (Sym2 (ι ⊕ L))) : Prop :=
  T.card ≤ K ∧ (∀ e ∈ T, ¬ e.IsDiag) ∧
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (ι ⊕ L)))).IsAcyclic ∧
    (∀ E ∈ Q.parts, 2 ≤ E.card → ∀ a ∈ E, ∀ b ∈ E, SgwJoin T (.inl a) (.inl b)) ∧
    ∀ v ∈ sgwVerts T, ∃ E ∈ Q.parts, 2 ≤ E.card ∧ ∃ a ∈ E, SgwJoin T v (.inl a)

end RieszChaos.ProofsB
