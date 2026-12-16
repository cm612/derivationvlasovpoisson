module

public import CoulombCutoff.Short.S5Consequences.Encounters

/-!
# Remark 6 (d): the collision count limit (statement only)

States Remark 6 (d) of rev4 (L786-793, R4.5.2; node A.S5.8): with `C_I` the number of unordered
pairs at distance at most `ε` at some time of a fixed sufficiently short interval `I ⊆ [0, T]`,
`C_I/(N² ε²) → (π/2) ∫_I ∫_{ℝ⁹} |v - w| f_t(x,v) f_t(x,w) dx dv dw dt` in probability.

Deviation D13: the paper only *cites* this from rev3 §6 (Theorem 3, `theo:visits`, `visitlaw`);
here it is the `Prop`-valued definition `EncounterCountLimit`, and it is **proved in Stage B**
(nodes B.1.4, B.6.x; `visits_holds`, with `ε = N^{-51/100}` as the case `β = 51/100`).
No theorem is stated in Stage A, so that Stage A closes without it.
Lean form: "sufficiently short" is `h₀ > 0` depending only on `ω, T, c, M, B` (rev3: `h₀`
depends on `‖∇E‖_∞`, bounded by `eq:bounds`); convergence in probability is `Tendsto` of the outer
measure of `{|C_I/(N²ε²) - limit| ≥ δ}` to `0` for every `δ > 0`; the datum is fixed and the
flows `Φ N` form a sequence.
Differs from the paper: the pair count `encounterCount` uses `Set.ncard` and the position
distance; the limit is the iterated integral over `t ∈ I` then `ℝ⁹ = Pos × Pos × Pos`.

Main declarations: `encounterCount`, `collisionRate`, `EncounterCountLimit`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- `C_I`: the number of unordered pairs `i < j` with `|x_i(t) - x_j(t)| ≤ ε` for some `t ∈ I`,
`ε = N^{-51/100}` (rev4 L786-787; A.S5.8). -/
noncomputable def encounterCount {N : ℕ} (Φ : ℝ → Config N → Config N) (I : Set ℝ)
    (Z₀ : Config N) : ℕ :=
  Set.ncard {p : Fin N × Fin N | p.1 < p.2 ∧
    ∃ t ∈ I, ‖(Φ t Z₀ p.1).1 - (Φ t Z₀ p.2).1‖ ≤ shortCutoff N}

/-- The limit `(π/2) ∫_I ∫_{ℝ⁹} |v - w| f_t(x,v) f_t(x,w) dx dv dw dt` (rev4 L788-791; A.S5.8). -/
noncomputable def collisionRate (f : ℝ → Phase → ℝ) (I : Set ℝ) : ℝ :=
  Real.pi / 2 * ∫ t in I, ∫ q : Pos × Pos × Pos,
    ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2)

/-- **Remark 6 (d)** (rev4 L786-793; R4.5.2; A.S5.8), as a `Prop`. Proved in Stage B (D13), from
rev3 Theorem 3 (`theo:visits`, B.1.4). -/
def EncounterCountLimit : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
        (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h₀ → ∀ δ : ℝ, 0 < δ →
          Tendsto (fun N : ℕ => initialLaw fin N
              {Z₀ | δ ≤ |(encounterCount (Φ N) (Set.Icc a b) Z₀ : ℝ) /
                  ((N : ℝ) ^ 2 * shortCutoff N ^ 2) - collisionRate f (Set.Icc a b)|})
            atTop (𝓝 0)

end CoulombCutoff
