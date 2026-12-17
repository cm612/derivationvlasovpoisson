module

public import CoulombCutoff.Infra.VP.SolutionOn
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Gluing classical solutions at a single time, time shifts, exhaustion

Auxiliary to infrastructure I5 (A.I5.3, A.I5.5; route in `harness/notes/A.I5.md`), not a numbered
paper item. The paper (rev4 L277--279) solves forward in time (Grass, Thm 4.2.1) and uses time
reversal for `t < 0`; it needs no uniqueness. Here two classical solutions that agree at one time
`t₀` are glued *at that time only* (`glueAt`): both are `C¹` and the equation fixes `∂ₜf(t₀)` from
`f(t₀)` and `E(t₀)`, so the full derivatives agree at `t₀` and the piecewise function is `C¹`.
This replaces the uniqueness theorem `vp_solution_unique_on` (now unused) in the assembly of
A.I5.5 and in the continuation argument of A.I5.3.

Main declarations: `glueAt`, `IsClassicalVPSolutionOn.glue`, `IsClassicalVPSolutionOn.timeShift`,
`IsClassicalVPSolutionOn.of_iUnion`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Topology

/-- The function equal to `f₁` up to time `t₀` and to `f₂` after `t₀`. -/
noncomputable def glueAt (t₀ : ℝ) (f₁ f₂ : ℝ → Phase → ℝ) : ℝ → Phase → ℝ :=
  fun t => if t ≤ t₀ then f₁ t else f₂ t

/-- `glueAt t₀ f₁ f₂ = f₁` up to `t₀`. -/
theorem glueAt_of_le {t₀ t : ℝ} {f₁ f₂ : ℝ → Phase → ℝ} (h : t ≤ t₀) :
    glueAt t₀ f₁ f₂ t = f₁ t := by simp [glueAt, h]

/-- `glueAt t₀ f₁ f₂ = f₂` from `t₀` on, if `f₁ t₀ = f₂ t₀`. -/
theorem glueAt_of_ge {t₀ t : ℝ} {f₁ f₂ : ℝ → Phase → ℝ} (h0 : f₁ t₀ = f₂ t₀) (h : t₀ ≤ t) :
    glueAt t₀ f₁ f₂ t = f₂ t := by
  unfold glueAt
  split_ifs with h'
  · rw [le_antisymm h' h, h0]
  · rfl

/-- At a time where two classical solutions agree, their joint derivatives agree (G1; M).
Hint: write `D = fderiv ℝ (↿fᵢ) (t₀, z)`; on `(0, ζ)` it is the derivative of the slice
`z ↦ fᵢ t₀ z` (`HasFDerivAt.comp` with `fun z => (t₀, z)`), equal for `i = 1, 2` since
`f₁ t₀ = f₂ t₀`; on `(1, 0)` use `equation`: `D (1, 0) = - D (0, (v, E_t₀ x))`, and
`selfField ω f₁ t₀ = selfField ω f₂ t₀` (`selfField_congr_time`); conclude with
`ContinuousLinearMap.ext` and `(τ, ζ) = τ • (1, 0) + (0, ζ)`. Differentiability of `↿fᵢ` at
`(t₀, z)` from `contDiffOn` on the open set `Jᵢ ×ˢ univ`. -/
theorem IsClassicalVPSolutionOn.fderiv_eq_of_eq {ω : ℝ} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → Phase → ℝ}
    (h₁ : IsClassicalVPSolutionOn ω J₁ f₁) (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂) (h0 : f₁ t₀ = f₂ t₀) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f₁ p.1 p.2) (t₀, z) =
      fderiv ℝ (fun p : ℝ × Phase => f₂ p.1 p.2) (t₀, z) := by
  sorry

/-- The glued function is differentiable at `(t₀, z)` with the common derivative (G2; L-M).
Hint: `HasFDerivWithinAt` on `{p | p.1 ≤ t₀}` from `↿f₁` (they agree there; `.congr`), on
`{p | t₀ ≤ p.1}` from `↿f₂` and `fderiv_eq_of_eq`; `HasFDerivWithinAt.union`, the union is
`univ` (`hasFDerivWithinAt_univ`). -/
theorem IsClassicalVPSolutionOn.hasFDerivAt_glueAt {ω : ℝ} {J₁ J₂ : Set ℝ}
    {f₁ f₂ : ℝ → Phase → ℝ} (h₁ : IsClassicalVPSolutionOn ω J₁ f₁)
    (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ} (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂)
    (h0 : f₁ t₀ = f₂ t₀) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => glueAt t₀ f₁ f₂ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f₁ p.1 p.2) (t₀, z)) (t₀, z) := by
  sorry

/-- The derivative of the glued function is that of `f₁` for `t ≤ t₀` and that of `f₂` for
`t ≥ t₀` (G3; L). Hint: for `t < t₀` (resp. `t > t₀`) the functions agree near `(t, z)`
(`Filter.EventuallyEq.fderiv_eq`, as `loc` in `exists_vpSolution_on_union`); at `t = t₀` use
`hasFDerivAt_glueAt` and `fderiv_eq_of_eq`. -/
theorem IsClassicalVPSolutionOn.fderiv_glueAt {ω : ℝ} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → Phase → ℝ}
    (h₁ : IsClassicalVPSolutionOn ω J₁ f₁) (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂) (h0 : f₁ t₀ = f₂ t₀) (p : ℝ × Phase) :
    (p.1 ≤ t₀ → p.1 ∈ J₁ → fderiv ℝ (fun q : ℝ × Phase => glueAt t₀ f₁ f₂ q.1 q.2) p =
        fderiv ℝ (fun q : ℝ × Phase => f₁ q.1 q.2) p) ∧
      (t₀ ≤ p.1 → p.1 ∈ J₂ → fderiv ℝ (fun q : ℝ × Phase => glueAt t₀ f₁ f₂ q.1 q.2) p =
        fderiv ℝ (fun q : ℝ × Phase => f₂ q.1 q.2) p) := by
  sorry

/-- Gluing at a single time (A.I5.3/A.I5.5 assembly; M, ~200 lines): two classical solutions on
open intervals `J₁, J₂ ∋ t₀` with `f₁ t₀ = f₂ t₀` give the classical solution `glueAt t₀ f₁ f₂`
on `(J₁ ∩ (-∞, t₀]) ∪ (J₂ ∩ [t₀, ∞))`. Hint: the domain is an open interval (`t₀` in both);
`C¹`: `contDiffOn_succ_iff_fderiv_of_isOpen`, differentiability from `fderiv_glueAt` /
`hasFDerivAt_glueAt`, continuity of `fderiv` by `ContinuousOn.union_of_isClosed` on the two
relatively closed halves (`fderiv_glueAt`); the field is `E[f₁]` for `t ≤ t₀` and `E[f₂]` for
`t ≥ t₀` (`selfField_congr_time`), so its continuity, that of `∇ₓE`, differentiability and the
equation follow piecewise; `field_bounded` split at `t₀` as in `exists_vpSolution_on_union`. -/
theorem IsClassicalVPSolutionOn.glue {ω : ℝ} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → Phase → ℝ}
    (h₁ : IsClassicalVPSolutionOn ω J₁ f₁) (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂) (h0 : f₁ t₀ = f₂ t₀) :
    IsClassicalVPSolutionOn ω ((J₁ ∩ Iic t₀) ∪ (J₂ ∩ Ici t₀)) (glueAt t₀ f₁ f₂) := by
  sorry

/-- Time shift (L, ~60 lines): the system is autonomous, so `t ↦ f (t - τ)` solves on `J + τ`.
Hint: as `IsClassicalVPSolutionOn.timeReverse`, with the affine map `(t, z) ↦ (t - τ, z)`
(`selfField` at time `t` of the shifted function is `selfField ω f (t - τ)`, by `rfl`). -/
theorem IsClassicalVPSolutionOn.timeShift {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (τ : ℝ) :
    IsClassicalVPSolutionOn ω ((fun t : ℝ => t - τ) ⁻¹' J) (fun t => f (t - τ)) := by
  sorry

/-- Exhaustion (L-M, ~100 lines): if `f` agrees on each `J n` (increasing) with a classical
solution `F n` on `J n`, then `f` is a classical solution on `⋃ n, J n`. Hint: every property but
`field_bounded` is local in `t` (copy the `loc` argument of `exists_vpSolution_on_union`); for
`[a, b]` with `a ∈ J n`, `b ∈ J m`, both lie in `J (max n m)` (monotone), so `[a, b] ⊆ J (max n m)`
(`ordConnected`) and the bound of `F (max n m)` applies; `isOpen_iUnion`, and the union of an
increasing family of intervals is an interval. -/
theorem IsClassicalVPSolutionOn.of_iUnion {ω : ℝ} {J : ℕ → Set ℝ} (hJ : Monotone J)
    {F : ℕ → ℝ → Phase → ℝ} (hF : ∀ n, IsClassicalVPSolutionOn ω (J n) (F n))
    {f : ℝ → Phase → ℝ} (hf : ∀ n, ∀ t ∈ J n, f t = F n t) :
    IsClassicalVPSolutionOn ω (⋃ n, J n) f := by
  sorry

end CoulombCutoff
