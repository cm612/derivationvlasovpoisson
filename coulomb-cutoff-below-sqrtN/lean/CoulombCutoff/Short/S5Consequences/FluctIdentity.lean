module

public import CoulombCutoff.Short.S5Consequences.Adjoint
public import CoulombCutoff.Short.S2Log.Defs

/-!
# Remark 7, steps (2) and (3): the derivative identity

Realises steps (2) and (3) of the sketch of Remark 7 (rev4 L809-820, R4.5.3, Q3; node A.S5.10):
with `ψ_s = ∇_v b_s`, the adjoint equation cancels the linear terms and
`√N d/ds ⟨𝒵_N(s), b_s⟩ = ½ ∬ h^{K_ε}_s 𝒵_N(s,dz) 𝒵_N(s,dz') + O(N ε²)` (oddness of `K_ε`,
`eq:centred`), and the quadratic term equals `-𝓡 + O(1)` (expansion, diagonal bounded after
centring), where `𝓡 = -(1/N) ∑_{i<j} U^{K_ε}_s(z_i, z_j)` is `Rcal` for `ψ = vGrad b`.

Lean form: with `fluctSum N b s Z = ∑_i (b_s(z_i) - ∫ b_s dμ_s) = √N ⟨𝒵_N(s), b_s⟩` and
`fluctPairing = N^{-1/2} fluctSum`, the combined identity (`fluct_derivative_identity`): along
the particle flow the derivative `d` of `s ↦ fluctSum N b s` (in the sense of `HasDNDerivAt`)
exists at every `(s, Z)`, `s ∈ [0, T]`, and `|d + 𝓡(s, Z)| ≤ C (1 + N ε²)` (`Nε² = N^{-1/50}`).
Q3 (sign): the paper has `+𝓡` in `eq:centred` and `-𝓡` here, because `eq:centred` defines
`𝓡 = -(1/N) ∑_{i<j} U`, while here the quadratic form is `+(1/N) ∑_{i<j} U + O(1)`; the Lean
statement is the displayed `-𝓡 + O(1)` and will report STATEMENT_ISSUE if the sign is wrong.
Differs from the paper: the two steps are combined into one deterministic inequality (the
paper's intermediate quadratic form is not displayed as a Lean object); the constant depends
on `ω, T, c, M, B` and the `C²_b` bound of `b`.

Main declarations: `fluctSum`, `fluctPairing`, `fluct_derivative_identity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `√N ⟨𝒵_N(s), φ⟩ = ∑_i (φ(z_i) - ∫ φ dμ_s)` (rev4 notation §2, Remark 7; A.S5.10). -/
noncomputable def fluctSum (f : ℝ → Phase → ℝ) {N : ℕ} (φ : ℝ → Phase → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  ∑ i, (φ s (Z i) - ∫ z, φ s z ∂(vlasovMeasure f s))

/-- The fluctuation pairing `⟨𝒵_N(s), φ⟩ = N^{-1/2} ∑_i (φ(z_i) - ∫ φ dμ_s)` for a fixed test
function `φ` (rev4 Remark 7; A.S5.10, A.S5.11). -/
noncomputable def fluctPairing (f : ℝ → Phase → ℝ) {N : ℕ} (φ : Phase → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * fluctSum f (fun _ => φ) s Z

/-- **Remark 7, steps (2)-(3)** (rev4 L809-820; A.S5.10; Q3): the derivative of the unnormalised
fluctuation `∑_i (b_s(z_i) - ∫ b_s dμ_s)` along the particle flow is `-𝓡 + O(1 + N ε²)`,
`ψ_s = ∇_v b_s`, for every configuration `Z`, `s ∈ [0, T]`, and every adjoint solution `b`
with `C²_b` bound `Λ`. -/
theorem fluct_derivative_identity :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
            ∃ d : ℝ, HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z d ∧
              |d + Rcal (vGrad b) ω f N s Z| ≤ C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  sorry

end CoulombCutoff
