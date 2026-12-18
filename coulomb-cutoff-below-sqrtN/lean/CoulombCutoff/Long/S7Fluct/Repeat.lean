module

public import CoulombCutoff.Long.S7Fluct.Identity
public import CoulombCutoff.Long.S7Fluct.RepeatAux
public import CoulombCutoff.Long.S7Fluct.RepeatInputs
public import CoulombCutoff.Long.S4Pair.Assembly
public import CoulombCutoff.Long.S5Paths.ProofPaths

/-!
# Repeating the proof of Proposition 5 for the linearised fluctuation (rev3 §7)

Realises the third paragraph of the proof of Theorem 4 (rev3 L2228-2248; node B.7.3, R3.7.3): repeat
the proof of `prop:log` with `-√N d/ds ⟨𝒵_N(s), b_s⟩` in place of `𝓡` (the change of variables and
its Jacobian estimate still use `g_s`; `ℓ = b_s` in `eq:taylor`, `𝔇_0 b_s = -𝓛_s b_s` depends only
on position, `𝔇_0 ψ = -∇_x b_s`; on a shell of radius `a` the additional projection and its gradient
cost `O(a)`; the remaining estimates use only these bounds, centring and `‖ψ‖_{C_b^1} ≲ 1`), and use
`eq:transfer` with a fixed `A > B + 1`. Conclusion: for fixed `t ∈ [0,T]` and `‖φ‖_{C_b²} ≤ 1`,
`|⟨𝒵_N(t) - 𝒴_N(t), φ⟩| ≲_D p/√N` outside a set of probability `O_D(N^{-D})`.

Lean form: `𝒵_N(t)`-pairing is `fluctPairing f φ t (Φ t Z₀)`, the pairing `⟨𝒴_N(t), φ⟩` is
`linFluctPairing f b t φ Z₀` (B.1.13), `p = pLong β κ N`; `‖φ‖_{C_b²} ≤ 1` is `IsC2Bounded 1 φ`.

Reading: `C` depends on `D, ω, T, β, c, κ, C₀`, the datum and `ϕ, C_g`, and is chosen before the
solution, the family `b`, `N`, `K_ε`, `Φ`, `t`, `φ` ("`≲_D`"); the probability is an outer measure
(D3), all `N ≥ 2` (D6). This node is the intermediate claim of Theorem 4's proof (the quantity
`⟨𝒵_N - 𝒴_N, φ⟩` for a single test function).

Proof (plan `harness/notes/repeat_plan/PLAN.md`): `zn_sub_yn_of_correction` (`RepeatAux`) deduces the
bound from `FluctCorrectionStatement` (Proposition 5 with `𝓡 := fluctRcalU`, the open leaf
`fluct_correction`, to be proved by the ψ-generic S4Pair layer, plan Part D) and from
Propositions 5 and 6 (`log_correction_of_pieces`, `paths_of_section5`, through Theorem 1 relative
to `g`). The fluctuation-specific inputs of the generic layer are in `RepeatInputs`.

Main declarations: `fluct_correction`, `Zn_sub_Yn_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Proposition 5 repeated for `-√N d/ds⟨𝒵_N(s), b_s⟩`** (rev3 L2228-2242; B.7.3, open leaf):
`FluctCorrectionStatement`. Proved by the ψ-generic S4Pair layer, harness/notes/repeat_plan/PLAN.md
Part D (risk H): the §3-§4 chain of Proposition 5 with `ψ = ∇_v b_s` in place of the score, the
change of variables still using `g_s`; inputs: `ℓ = b_s` in `eq:taylor` (`fluct_taylor_identity`,
`𝔇_0 ψ = -∇_x b_s`, `vGrad_hasDerivAt_along`), joint differentiability of `ψ`
(`vGrad_differentiableAt_window`), `eq:replace` (`fluctDerivLong_add_RcalU_le`), `‖ψ‖_{C_b^1} ≤ Λ`;
the centring projections of `U^Q` on a shell cost `O(a)` (rev3 L2236-2241). -/
theorem fluct_correction : FluctCorrectionStatement := by
  sorry

/-- **`|⟨𝒵_N(t) - 𝒴_N(t), φ⟩| ≲_D p/√N`** (rev3 L2245-2248, R3.7.3; B.7.3). -/
theorem Zn_sub_Yn_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, IsC2Bounded 1 ζ →
      initialLaw fin N {Z₀ |
        C * (pLong β κ N / Real.sqrt N) <
          |fluctPairing f ζ t (Φ t Z₀) - linFluctPairing f b t ζ Z₀|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) :=
  zn_sub_yn_of_correction fluct_correction log_correction_of_pieces paths_of_section5

end CoulombCutoff
