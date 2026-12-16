module

public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Remark 7: the adjoint linearised equation

Realises the first sentence of the sketch of Remark 7 (rev4 L796-831, R4.5.3; node A.S5.9): for
`t ∈ [0, T]` and a test function `φ`, the adjoint linearised equation
`(∂_s + v·∇_x + E_s·∇_v) b_s(x,v) = -∫ K(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw`, `b_t = φ`,
has a solution with `b_s ∈ C_b²` on `[-1, T+1]`, with bounds depending only on `ω, T, c, M, B`
and the `C²_b` norm of `φ` ("iteration along characteristics and Poisson estimates").

Lean form: `IsAdjointEquation` is the equation (for `s ∈ (-1, T+1)`, `b` jointly `C¹` there),
`IsAdjointSolution` adds `b_t = φ`; `AdjointC2b T Λ b` says `b_s ∈ C²` with
`‖∇^k b_s‖ ≤ Λ` for `k ≤ 2`, `s ∈ [-1, T+1]`; `adjoint_solution_C2b` is existence in this class.
`vGrad b s z = ∇_v b_s(z)` is the test field `ψ_s` of step (2).
Differs from the paper: the equation is on the open window `(-1, T+1)` (so that `fderiv` is the
two-sided derivative); uniqueness of `b` is not claimed (not needed: later statements quantify
over every such `b`); `φ ∈ C²` with `C²_b` norm `≤ Λ` suffices (the paper takes `C_c^∞`); the
derivative of `b` in `(s, z)` is the Fréchet derivative along `(1, (v, E_s(x)))` as in
`IsClassicalVPSolution`.

Main declarations: `vGrad`, `adjointSource`, `IsAdjointEquation`, `IsAdjointSolution`,
`AdjointC2b`, `adjoint_solution_C2b`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The velocity gradient `∇_v b_s(x, v)` of a time-dependent function (A.S5.9); with
`ψ_s = vGrad b s` it is the family used in Proposition 3 for Remark 7. -/
noncomputable def vGrad (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : Pos :=
  gradient (fun w : Pos => b s (z.1, w)) z.2

/-- The source `∫ K(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw` of the adjoint equation (A.S5.9). -/
noncomputable def adjointSource (ω : ℝ) (f b : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : ℝ :=
  ∫ z', inner ℝ (coulombKernel ω (z'.1 - x)) (vGrad b s z') * f s z'

/-- The adjoint linearised equation of Remark 7 on the window `(-1, T+1)` (A.S5.9):
`(∂_s + v·∇_x + E_s·∇_v) b = -∫ K(y - x)·∇_w b f_s dy dw`, `b` jointly `C¹` there. -/
structure IsAdjointEquation (ω : ℝ) (f : ℝ → Phase → ℝ) (T : ℝ) (b : ℝ → Phase → ℝ) :
    Prop where
  /-- Joint `C¹` regularity on the window. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2)
    (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ)
  /-- The equation. -/
  equation : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ x v : Pos,
    fderiv ℝ (fun p : ℝ × Phase => b p.1 p.2) (s, (x, v)) (1, (v, selfField ω f s x)) =
      -adjointSource ω f b s x

/-- A solution of the adjoint equation with `b_t = φ` (A.S5.9). -/
structure IsAdjointSolution (ω : ℝ) (f : ℝ → Phase → ℝ) (T t : ℝ) (φ : Phase → ℝ)
    (b : ℝ → Phase → ℝ) : Prop extends IsAdjointEquation ω f T b where
  /-- Terminal condition. -/
  terminal : b t = φ

/-- `b_s ∈ C_b²` on `[-1, T+1]` with `‖∇^k b_s‖ ≤ Λ` for `k ≤ 2` (A.S5.9). -/
structure AdjointC2b (T Λ : ℝ) (b : ℝ → Phase → ℝ) : Prop where
  /-- `C²` in the phase variable. -/
  contDiff : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (b s)
  /-- Bounds on the derivatives of order `0, 1, 2`. -/
  bound : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ k : ℕ, k ≤ 2 → ∀ z,
    ‖iteratedFDeriv ℝ k (b s) z‖ ≤ Λ

/-- **Remark 7, step (1)** (rev4 L805-808; A.S5.9): for `t ∈ [0, T]` and `φ ∈ C²` with
`‖∇^k φ‖ ≤ Λ` (`k ≤ 2`) the adjoint equation has a solution `b` with `b_s ∈ C_b²` on `[-1, T+1]`,
bound `C` depending only on `ω, T, c, M, B, Λ`. -/
theorem adjoint_solution_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ →
          (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ Λ) →
          ∃ b : ℝ → Phase → ℝ, IsAdjointSolution ω f T t φ b ∧ AdjointC2b T C b := by
  sorry

end CoulombCutoff
