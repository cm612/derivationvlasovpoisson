module

public import RieszChaos.ProofsB.MshSSC
public import RieszChaos.ProofsB.MicGraph
public import RieszChaos.ProofsB.ShlM1Sup

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Hypothesis (others prove it): the L² bound of M1, `shl_M1_L2` of `shl_statements.md`,
written with `shlP` and `shlHint` unfolded. -/
def indcM1L2 : Prop :=
  ∀ {α T : ℝ} {χ : ℝ → ℝ} {d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase},
    1 < α → α ≤ 2 → 0 ≤ d → d ≤ 2 - α → d < 1 / 2 → SmoothCutoff χ →
    BaseProfile α T f → IsVlasovFrame α T f Φ →
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → s ∈ Set.Icc (0 : ℝ) T →
        (∀ z : Phase, ∫⁻ z', ENNReal.ofReal
            (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s z z' ^ 2)
              ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) ∧
        (∀ z' : Phase, ∫⁻ z, ENNReal.ofReal
            (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s z z' ^ 2)
              ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) ∧
        (∀ z : Phase, ∫⁻ z', ENNReal.ofReal
            ((∫ u in (0 : ℝ)..h,
              shellSymmetrisedKernel α χ r f (micClamp T (s + u))
                (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')) ^ 2)
              ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d)))

/-- Hypothesis (others prove it): the independence estimate `ind_independent`
(TARGET of `harness/PLAN-SHORTPROOF.md`). -/
def indcIndependent : Prop :=
  ∀ {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {d : ℝ},
    1 < α → α ≤ 2 → 0 ≤ d → d ≤ 2 - α → d < 1 / 2 → d ≤ 3 / 20 →
    BaseProfile α T f → IsVlasovFrame α T f Φ → SmoothCutoff χ →
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ S : ℝ → Config N → Config N, IsRieszParticleFlow α S →
      ∀ r h b s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → 0 < b → b ≤ 1 → s ∈ Set.Icc (0 : ℝ) T →
        configL1Norm f s (fun Z =>
          particleTransportDerivative T S
            (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ) s Z +
          pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) ≤
        C * (h ^ (-1 / 2 : ℝ) * r ^ d + (N : ℝ) * h ^ (2 : ℝ) * r ^ d * b ^ (1 + d) +
          (N : ℝ) ^ (-1 / 2 : ℝ) * h ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d))

end RieszChaos.ProofsB
