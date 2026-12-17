module

public import CoulombCutoff.Long.S1Intro.FluctDefs

/-!
# The adjoint linearised equation on `[-1, T+1]` for rev3 data (rev3 §7)

Realises the first paragraph of the proof of Theorem 4 (rev3 L2188-2206; node B.7.1, R3.7.1): the
adjoint equation `eq:adjoint` is solved on `[-1, T+1]` and
`sup_s ‖b_s‖_{C_b^j} ≲_T ‖φ‖_{C_b^j}`, `j = 0, 2`; "iteration along characteristics gives existence,
uniqueness and the two bounds". It extends the rev4 existence statement `adjoint_solution_C2b`
(A.S5.9: `C²_b` bounds depending on `Λ`, no uniqueness, no `j = 0` bound, datum `IsShortDatum`) to
data of `eq:data`.

Lean form:
* `adjoint_bounds`: for `ω, T` and a datum `(W, n, f_in)` there is `C` such that for every classical
  solution `f` with `f 0 = f_in`, `t ∈ [0, T]` and `φ ∈ C²_b` there is `b` solving `eq:adjoint` with
  `b_t = φ` (`IsAdjointSolution`), with `C²_b` norm `≤ C Λ` whenever `φ` has `C²_b` norm `≤ Λ`
  (`j = 2`) and `sup |b_s| ≤ C M` whenever `sup |φ| ≤ M` (`j = 0`), for `s ∈ [-1, T+1]`;
* `adjoint_unique`: two solutions in the class (`C²_b` bounds on `[-1,T+1]`) agree for `s ∈ (-1, T+1)`;
* `exists_adjointFamily`: the solution operator `IsAdjointFamily` (B.1.13) exists, so the
  hypothesis `IsAdjointFamily` of Theorem 4 is not vacuous.

Differs from the paper: the paper does not state uniqueness as a separate claim; uniqueness is
within the class of `C²_b` bounded solutions on the open window `(-1, T+1)` (the equation is
imposed on the open window, as in A.S5.9); `C` depends on `ω, T` and the datum only.

Main declarations: `adjoint_bounds`, `adjoint_unique`, `exists_adjointFamily`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Solution of the adjoint equation and its bounds** (rev3 L2188-2206, R3.7.1; B.7.1). -/
theorem adjoint_bounds :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C : ℝ, 0 < C ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
        ∃ b : ℝ → Phase → ℝ, IsAdjointSolution ω f T t ζ b ∧
          (∀ Λ : ℝ, IsC2Bounded Λ ζ → AdjointC2b T (C * Λ) b) ∧
          (∀ M : ℝ, (∀ z, |ζ z| ≤ M) → ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, |b s z| ≤ C * M) := by
  sorry

/-- **Uniqueness of the adjoint solution** (rev3 L2205-2206, R3.7.1; B.7.1): two solutions of
`eq:adjoint` with the same final datum and `C²_b` bounds on `[-1, T+1]` coincide on `(-1, T+1)`. -/
theorem adjoint_unique :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, ∀ b b' : ℝ → Phase → ℝ,
        IsAdjointSolution ω f T t ζ b → (∃ Λ : ℝ, AdjointC2b T Λ b) →
        IsAdjointSolution ω f T t ζ b' → (∃ Λ : ℝ, AdjointC2b T Λ b') →
        ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), b s = b' s := by
  sorry

/-- **The solution operator exists** (rev3 L291-296, L2188-2206; B.7.1): for `ω, T`, a datum and a
classical solution `f` with `f 0 = f_in` there is an `IsAdjointFamily` (B.1.13). -/
theorem exists_adjointFamily :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
        ∃ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b := by
  sorry

end CoulombCutoff
