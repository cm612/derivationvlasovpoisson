module

public import CoulombCutoff.Infra.VP.LocalIteration
public import CoulombCutoff.Infra.VP.Glue
public import CoulombCutoff.Infra.VP.AprioriBound

/-!
# Continuation forward in time (A.I5.3)

Part of the decomposition of A.I5.3 (route in `harness/notes/A.I5.md`; paper: rev4 L277--279,
Grass, Thm 4.2.1). Continuation without uniqueness: a solution on `(-δ₀, S)` is extended by
restarting at a time `t₁ ∈ [S - h, S)` with the local existence theorem and gluing at `t₁` only
(`IsClassicalVPSolutionOn.glue`). The restart datum `f t₁` is a local datum with tail constant
`A(ω, T, c, M, B)` by the Lagrangian a priori bound (`vpFlowOn_apriori`, A.I5.1, which applies to
solutions on intervals via `exists_vpFlowOn`), so the step `h` depends only on `T`, and a
sequence of extensions exhausts `(-δ₀, ∞)`.

The bound on `∇ log f t` needed for a restart is not a consequence of `IsClassicalVPSolutionOn`
(which does not bound `∇ₓE` in `x`): it is carried along (`IsGoodForward`), from the local
existence theorem.

Main declarations: `IsGoodForward`, `isLocalDatum_of_solutionOn`, `vp_extend_forward`,
`exists_limit_of_extend`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter

/-- A forward solution on `(-δ₀, S)` with datum `f_in` at `0`, and `∇ log f_t` bounded for each
`t ∈ [0, S)` (the restart property). -/
def IsGoodForward (ω δ₀ : ℝ) (fin : Phase → ℝ) (S : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  IsClassicalVPSolutionOn ω (Ioo (-δ₀) S) f ∧ f 0 = fin ∧
    ∀ t ∈ Ico 0 S, ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B₁

/-- The time-`t` slice of a solution with short datum is a local datum with tail constant
depending only on `ω, T, c, M, B` (C2, M, ~80 lines). Hint: `exists_vpFlowOn` gives the frame on
`[0, t]`; `vpFlowOn_apriori` gives `‖E_s‖ ≤ C` on `[0, t]`, so the frozen field is bounded by `C`
and `DispLe φ t (1 + C T)` (`norm_image_sub_le_of_norm_deriv_le_segment'` on the velocity);
`IsVPFlowOn.le_exp_of_dispLe` with `IsShortDatum.exists_le_exp` gives
`f t z ≤ A e^{c(1 + C T)} e^{-c|v|}`; positivity from `transport`; mass and integrability from
`IsVPFlowOn.mass`; `C¹` of the slice from `contDiffOn` on the open set `J ×ˢ univ`
(`ContDiffOn.comp` with `z ↦ (t, z)`). -/
theorem isLocalDatum_of_solutionOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ A : ℝ, ∀ (J : Set ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolutionOn ω J f → (0 : ℝ) ∈ J → t ∈ J → 0 ≤ t →
      t ≤ T → f 0 = fin →
      (∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B₁) → IsLocalDatum A c (f t) := by
  sorry

/-- One continuation step (C6, M, ~120 lines): the step `h ∈ (0, 1]` depends only on
`ω, c, M, B, T`. Hint: `A` from `isLocalDatum_of_solutionOn ω T c M B`, `δ` from
`vp_local_existence_uniform ω A c`, `h = min 1 (δ / 2)`; restart time `t₁ = max 0 (S - h)`
(`0 ≤ t₁ < S ≤ T`); local solution `u` from `f t₁`, shifted by `t₁`
(`IsClassicalVPSolutionOn.timeShift`, on `(t₁ - δ, t₁ + δ)`); `g = glueAt t₁ f (u (· - t₁))`
(`IsClassicalVPSolutionOn.glue`), whose domain contains `(-δ₀, S + h)` (`t₁ + δ ≥ S + h`), then
`mono`; `g 0 = f 0` and `g t = f t` for `t ≤ S - 1 ≤ t₁` (`glueAt_of_le`); the `∇ log` bounds come
from `f` for `t ≤ t₁` and from `u` for `t ≥ t₁` (`glueAt_of_ge`). -/
theorem vp_extend_forward {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B δ₀ : ℝ) (hδ₀ : 0 < δ₀) (T : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ (fin : Phase → ℝ) (S : ℝ) (f : ℝ → Phase → ℝ), IsShortDatum c M B fin →
      0 < S → S ≤ T → IsGoodForward ω δ₀ fin S f →
      ∃ g, IsGoodForward ω δ₀ fin (S + h) g ∧ ∀ t ≤ S - 1, g t = f t := by
  sorry

/-- Exhaustion by successive extensions (C7, M, ~100 lines; abstract). Hint: choose the
extension (`Classical.choose`) with `T = ⌈S⌉₊` and iterate (`Nat.rec`) from `(S₀, f₀)`:
`Sₙ₊₁ = Sₙ + h(⌈Sₙ⌉₊)`; if `Sₙ ≤ K` for all `n` then every step is at least
`min_{k ≤ ⌈K⌉₊} h k > 0`, a contradiction, so `Sₙ → ∞`; consistency `F m t = F n t` for
`t ≤ Sₙ - 1`, `m ≥ n`, by induction (`Sₙ - 1 ≤ Sₘ - 1`); `f t = F n t` for the first `n` with
`t ≤ Sₙ - 1` (`Nat.find`). -/
theorem exists_limit_of_extend {X : Type*} (P : ℝ → (ℝ → X) → Prop) {S₀ : ℝ} {f₀ : ℝ → X}
    (hS₀ : 0 < S₀) (h₀ : P S₀ f₀)
    (hext : ∀ T : ℝ, ∃ h : ℝ, 0 < h ∧ ∀ (S : ℝ) (f : ℝ → X), 0 < S → S ≤ T → P S f →
      ∃ g, P (S + h) g ∧ ∀ t ≤ S - 1, g t = f t) :
    ∃ (S : ℕ → ℝ) (F : ℕ → ℝ → X) (f : ℝ → X), Monotone S ∧ Tendsto S atTop atTop ∧
      (∀ n, 0 < S n ∧ P (S n) (F n)) ∧ ∀ n, ∀ t ≤ S n - 1, f t = F n t := by
  sorry

end CoulombCutoff
