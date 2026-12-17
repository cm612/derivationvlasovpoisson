module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Short.S5Consequences.Adjoint

/-!
# The bias estimate (rev3 `eq:bias`)

Realises `eq:bias` of rev3 (L330-337; node B.1.10, R3.1.6): for a single test function `φ ∈ C_b²`,
centring of the linearised fluctuations gives a better rate than `eq:tv`,
`sup_{t ≤ T} |∫ φ (F_N^{(1)}(t) - f_t) dz| ≲_ν N^{-1+α_β+ν} ‖φ‖_{C_b²}`.
Proved in §7 (L2250-2253): "by symmetry, centring of `𝒴_N` and the deterministic bound `O(√N)` on the
exception, we deduce `eq:bias` by taking expectations and dividing by `√N`" (from `Zn_sub_Yn_bound`).

Lean form: `F_N^{(1)}(t)` is `marginalLaw Φ fin t 1 _` on `Config 1 = Fin 1 → Phase` and `∫ φ F_N^{(1)}`
is `∫ Z, φ (Z 0) d(marginalLaw …)`; `∫ φ f_t dz` is the Bochner integral of `φ f_t`.
`‖φ‖_{C_b²} ≤ Λ` is `IsC2Bounded Λ φ`, and `C` does not depend on `Λ`.

Reading: hypotheses of Theorem 1 as in `LongMainStatement` (extended range, D17); `C` depends on
`ω, T, β, c, C₀, ν` and the datum, chosen before `f`, `N`, `K_ε`, `Φ`, `φ`; `N ≥ 2` (D6). The
inequality is `≲_ν` for a fixed `ν > 0`; 

Main declarations: `bias_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:bias`** (rev3 L334-337, R3.1.6; B.1.10). -/
theorem bias_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ ν : ℝ, 0 < ν →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, ∀ hN : 2 ≤ N, ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (Λ : ℝ) (φ : Phase → ℝ), IsC2Bounded Λ φ →
        |(∫ Z, φ (Z 0) ∂(marginalLaw Φ fin t 1 (by omega))) - ∫ z, φ z * f t z| ≤
          C * (N : ℝ) ^ (-1 + alphaBeta β + ν) * Λ := by
  sorry

end CoulombCutoff
