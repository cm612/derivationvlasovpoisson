module

public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S5Consequences.FluctIdentity

/-!
# The derivative identity for the linearised fluctuation (rev3 §7)

Realises the second paragraph of the proof of Theorem 4 (rev3 L2208-2226; node B.7.2, R3.7.2):
for `ψ := ∇_v b_s`,
`√N d/ds ⟨𝒵_N(s), b_s⟩ = ∑_i (ψ(z_i)·ΔF_i - 𝓛_s b_s(x_i)) + N ∫ f_s 𝓛_s b_s dz
 = (1/N) ∑_{i<j} U^{K_ε}(z_i, z_j) + O(1)`,
where `U^Q` is the centred kernel obtained from `h^Q(z) = ψ(z)·E^Q(x) + L^Q(x)` (the projection in
the second variable of `(ψ(z) - ψ(z'))·Q(x - x')`) by subtracting `h^Q(z) + h^Q(z') - ∫ h^Q dμ_s`,
with `K, f_s` replaced by `Q, g_s` (`μ_s = g_s dz`, `g` the reference density of `eq:g`).

Lean form: the rev4 identity `fluct_derivative_identity` (A.S5.10, hard-wired to `maxCutoffKernel`
and `ε = N^{-51/100}`, data `IsShortDatum`) is not reused; the rev3 statement is for any cutoff
kernel of the class `eq:core` with `ε = N^{-β}`. The Stage A objects `UQ`, `hQ`, `fluctSum`,
`HasDNDerivAt`, `vGrad`, `IsAdjointEquation`, `AdjointC2b` are reused: the derivative `d` of
`s ↦ ∑_i (b_s(z_i(s)) - ∫ b_s dμ^f_s)` along the flow `Φ` (`√N ⟨𝒵_N(s), b_s⟩ = fluctSum f b s Z(s)`)
exists and `|d - N⁻¹ ∑_{i<j} U^{K_ε}_s(z_i, z_j)| ≤ C`.

Differs from the paper: the `O(1)` is `C` uniform in `N ≥ 2`, `s ∈ [0, T]`, `Z`, `b` with `C²_b`
bound `Λ` (the paper takes `‖φ‖_{C_b²} ≤ 1`, hence `Λ` depends on it; `C` depends on `Λ`); the
paper's field errors `O(N^{-1} + ε²)` per particle sum to `O(1)` because `N ε² ≤ 1` for `β ≥ 1/2`.

Main declarations: `fluct_derivative_identity_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **The derivative identity** (rev3 L2208-2226, R3.7.2; B.7.2). -/
theorem fluct_derivative_identity_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      ∃ d : ℝ, HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z d ∧
        |d - (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
            UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) (vGrad b s) Kε (Z i) (Z j)| ≤ C := by
  sorry

end CoulombCutoff
