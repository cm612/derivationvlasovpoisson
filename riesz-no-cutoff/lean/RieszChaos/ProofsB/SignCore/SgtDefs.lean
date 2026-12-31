module

public import RieszChaos.ProofsB.SignCore.SgwDefs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import RieszChaos.ProofsB.Cut.ForestMarked
public import RieszChaos.ProofsB.Sign.G1ScaleLinks

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The labels which are marks of no block. -/
abbrev SgtOut {ι : Type} {N : ℕ} (lam : ι → Finset (Fin N)) : Type := {p : Fin N // ∀ e, p ∉ lam e}

/-- The marks of a vertex of the contracted graph. -/
def sgtPts {ι : Type} {N : ℕ} (lam : ι → Finset (Fin N)) : ι ⊕ SgtOut lam → Finset (Fin N)
  | .inl e => lam e
  | .inr p => {p.1}

open scoped Classical in
/-- Contracted edge weights: the sum over the marks. -/
noncomputable def sgtW {ι : Type} {N : ℕ} (lam : ι → Finset (Fin N)) (w : Sym2 (Fin N) → ℝ) :
    Sym2 (ι ⊕ SgtOut lam) → ℝ :=
  Sym2.lift ⟨fun a b => if a = b then 0 else
      ∑ p ∈ sgtPts lam a, ∑ q ∈ sgtPts lam b, w s(p, q), fun a b => by
    by_cases h : a = b
    · subst h; rfl
    · show (if a = b then (0:ℝ) else _) = (if b = a then (0:ℝ) else _)
      simp only [h, Ne.symm h, ↓reduceIte]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [Sym2.eq_swap]⟩

/-- The kinds of edges in the integral over the good set. -/
inductive SgtKind
  | visit
  | potential (t : ℝ) (S : Pos → ℝ≥0∞)
  | link

/-- The value of an edge. -/
noncomputable def sgtVal (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N) (Z : Config N) :
    SgtKind → ℝ≥0∞
  | .visit => ENNReal.ofReal (switchS D.row N (Z i) (Z j))
  | .potential t S => S (cut_tree_position D n N s i j t Z)
  | .link => ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z i j)

/-- The cost of an edge. -/
noncomputable def sgtCost (r : ScalesRow) (N : ℕ) : SgtKind → ℝ≥0∞
  | .visit => ENNReal.ofReal (signM r N)
  | .potential _ S => ∫⁻ y, S y
  | .link => ENNReal.ofReal (G.linkD r N * signH r N ^ 2 / N)

end RieszChaos.ProofsB
