module

public import CoulombCutoff.Long.S5Paths.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# rev3 §5.1: the motion of a finite group (Lemma 13, `lem:group`, node B.5.1)

Realises Lemma 13 of rev3 (L1536-1547): let `G` be odd with `|G(y)| ≤ C(ε + |y|)⁻²` and consider
`r` particles interacting through `G/N` with additional integrable accelerations `b_i` on
`I = [t_0, t_1]`; with mean `b̄ = r⁻¹ ∑ b_i` there is `C_r`, depending only on `C` and `r`, such that
`max_i sup_{t∈I} |V_i(t) - V_i(t_0) - ∫_{t_0}^t b̄| ≤ C_r(η + ∫_I ∑_i |b_i - b̄| ds)`,
`η² = 1/(Nε)`.  (The lemma applies "even to particles trapped in the core".)

Lean form: trajectories `X_i, V_i : ℝ → ℝ³` satisfying the integral equations
`V_i(t) = V_i(t_0) + ∫_{t_0}^t ((1/N)∑_{j≠i} G(X_i - X_j) + b_i)`, `X_i(t) = X_i(t_0) + ∫ V_i`
(so no differentiability of `V` is assumed; `b_i` interval integrable).
Differs from the paper: `G` is assumed measurable (implicit in the integrals); `N ≥ 1` and
`ε > 0` are explicit; `r ≥ 1`; `C_r` is chosen after `C, r` and before `N, ε, G`, as printed
("depending only on `C` and `r`"); `X_i` continuous on `I` (implied by the integral equation).

Main declarations: `GroupMotionStatement`, `group_motion`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 13** (rev3 L1536-1547; B.5.1); see the module docstring. -/
def GroupMotionStatement : Prop :=
  ∀ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∃ Cr : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
  ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
  (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
    (∀ i, IntervalIntegrable (b i) volume t₀ t₁) →
    (∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁)) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
    ∀ i, ∀ t ∈ Set.Icc t₀ t₁,
      ‖V i t - V i t₀ - ∫ s in t₀..t, (r : ℝ)⁻¹ • ∑ j, b j s‖ ≤
        Cr * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) +
          ∫ s in t₀..t₁, ∑ j, ‖b j s - (r : ℝ)⁻¹ • ∑ k, b k s‖)

/-- rev3 Lemma 13 (`lem:group`, L1536-1547; B.5.1). Route: induction on `r`, projection on the
relative velocity. -/
theorem group_motion : GroupMotionStatement := by
  sorry

end CoulombCutoff
