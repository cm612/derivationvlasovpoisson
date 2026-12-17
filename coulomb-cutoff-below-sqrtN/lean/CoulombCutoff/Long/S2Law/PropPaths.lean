module

public import CoulombCutoff.Long.S2Law.ReferenceDensity

/-!
# Proposition 6 of rev3: comparison of trajectories (`prop:paths`)

Realises Proposition 6 of rev3 ("Comparison of trajectories", L691-696; node B.2.2): under the
assumptions of Theorem 1, for fixed `B, D > 0`, up to the first time `λ` reaches `Bp` (or up to
`T` if it does not), the maximal trajectory error is at most `C_{B,D} η` except with probability
`O_{B,D}(N^{-D})`.

Objects: `λ(t) = log(F_N(t,Z(t))/G_t(Z(t)))`, `G_t = g_t^{⊗N}` (`logRatio` with the reference
density `g = referenceDensity ϕ Cg W fin φ N`, B.2.8), `p = pLong β κ N`, `η = etaScale β N`,
`Z̄_i(t) = φ_{t,0}(Z_i(0))`, `d = phaseDist` (B.1.12).

Reading of the printed statement:
* "up to the first time `λ` reaches `Bp`": the times `t ∈ [0, T]` with `λ(s) < Bp` for all
  `s ∈ [0, t)` (the stopping time itself included); the bad event is that at one of these times
  some `d(Z_i(t), Z̄_i(t)) > C η`;
* one constant `C` serves as `C_{B,D}` and as the constant in `O_{B,D}(N^{-D})`; it depends on
  `B, D`, `κ`, the choices `ϕ, Cg` of `eq:g` and the dependencies of Theorem 1, and is chosen
  before `f`, `N`, `K_ε`, `Φ`;
* the assumptions of Theorem 1 and the extended range (§5.7) are read as in
  `LongMainStatement`; `κ ∈ (0, 10^{-5})` is a parameter (L610).
Differs from the paper: D3 (outer measure), D6 (`N ≥ 2`), D17, D19.

Main declarations: `PathsStatement`, `paths_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Proposition 6 of rev3** (`prop:paths`, L691-696; B.2.2); see the module docstring for the
reading of the quantifiers. -/
def PathsStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000), ∀ B D : ℝ, 0 < B → 0 < D →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
  ∀ ϕ : Phase → ℝ, IsMollifier ϕ → ∀ Cg : ℝ, MollifierConstant ϕ Cg W fin → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
            (∀ s ∈ Set.Ico (0 : ℝ) t,
              logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin s Z₀ < B * pLong β κ N) ∧
            ∃ i, C * etaScale β N < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 Proposition 6 (`prop:paths`, L691-696; B.2.2). Route: §5 (L1519-2018). -/
theorem paths_holds : PathsStatement := by
  sorry

end CoulombCutoff
