module

public import CoulombCutoff.Long.S1Intro.FluctDefs

/-!
# Theorem 3 of rev3: close encounters (`theo:visits`, `eq:visitlaw`)

Realises Theorem 3 of rev3 ("Close encounters", L267-279; node B.1.4): under the assumptions of
Theorem 1 there is `h₀ > 0` depending only on `‖∇E‖_∞` such that for any `D, ν > 0`, with `C`
as in Theorem 1, with probability `≥ 1 - C N^{-D}`, simultaneously on all closed intervals
`I ⊆ [0, T]` of length at most `h₀`,
`|C_I/(N²ε²) - (π/2) ∫_I ∫_{ℝ⁹} |v - v'| f_t(x,v) f_t(x,v') dx dv dv' dt| ≤ C N^{-δ_β + ν}`.

Reading of the printed statement:
* "`h₀` depending only on `‖∇E‖_∞`": for every bound `G` there is `h₀(G) > 0` that works for
  every setting with `|∇_x E_t(x)| ≤ G` on `[0, T] × ℝ³`; `h₀` is chosen before everything else
  (it depends on nothing but `G`);
* "with `C` as in that theorem": a constant with the dependencies of Theorem 1 (`ω, T, β, C₀, D,
  ν, c`, the datum), chosen before `f`, `N`, `K_ε`, `Φ`;
* the assumptions of Theorem 1, the extended range and the probability are read as in
  `LongMainStatement` (D3 outer measure, D6 `N ≥ 2`, D17, D19);
* closed intervals are `[a, b]` with `0 ≤ a ≤ b ≤ T`, `b - a ≤ h₀` (degenerate ones included);
  `C_I` is `pairEncounterCount Φ ε I` (unordered pairs within distance `ε` at some `t ∈ I`), the
  main term is `collisionRate f I` (A.S5.8, reused).
Differs from the paper: no measurability of the event is claimed (D3).

Main declarations: `VisitsStatement`, `visits_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Theorem 3 of rev3** (`theo:visits`, `eq:visitlaw`, L267-279; B.1.4); see the module
docstring for the reading of the quantifiers. -/
def VisitsStatement : Prop :=
  ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
            C * (N : ℝ) ^ (-deltaBeta β + ν) <
              |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                  ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 Theorem 3 (`theo:visits`, L267-279; B.1.4). Route: §6.1 (L2026-2133). -/
theorem visits_holds : VisitsStatement := by
  sorry

end CoulombCutoff
