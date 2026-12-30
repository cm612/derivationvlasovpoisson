module

public import RieszChaos.Information.FixedDefs
public import RieszChaos.ProofsB.InfoData.AffinityModulus
public import RieszChaos.ProofsB.InfoGram.FixedFiniteOscillatoryClosure
public import RieszChaos.ProofsB.InfoGram.FixedDistributionClosure

/-! # Headline statements of `Information/Fixed`

The definitions and elementary lemmas are in `RieszChaos.Information.FixedDefs`. -/

set_option linter.style.haveILetI false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace RieszChaos

/-- **Support node (`eq:aff-mod`, TeX 2748–2751).**  The affinity modulus
`|𝒜(F_t,Q_t) - 𝒜(F_u,Q_u)| ≤ C_L sqrt{N |t-u|}` on `[0,T]`, with `C_L`
independent of `N, t, u`. -/
theorem theorem_fixed_affinity_modulus
    {T : ℝ} (x : FixedDatumRaw) (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) :
    ∃ C_aff : ℝ, 0 ≤ C_aff ∧
      ∀ N : ℕ, 1 ≤ N → ∀ t u : ℝ,
        t ∈ fixedTimeInterval T → u ∈ fixedTimeInterval T →
        |fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t -
            fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) u| ≤
          C_aff * Real.sqrt ((N : ℝ) * |t - u|) := by
  exact ProofsB.w1_theorem_fixed_affinity_modulus x hx choice

/-- **Analytic theorem (finite-regularity construction, `eq:fixed`,
TeX 2492–2499).**  For every integer `M ≥ 6` and real `P ≥ 1` there are a
positive `C^M` initial probability density (encoded by `IsFiniteFixedDatum`)
and constants `T, C > 0` such that, for both reference choices `Q_t`, for
all sufficiently large `N`,
`sup_{T/2 ≤ t ≤ T} F_t {Λ_t ≤ P log N} ≤ C N^{-P}`.
The derivatives of `f_t` through order `M` decay rapidly on `[0,T]` and
`ψ_t` is bounded and Lipschitz by the fields of `IsFiniteFixedDatum`. -/
theorem theorem_fixed_finite (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T N choice (fixedDatumFlows x N)
            (fixedDatumProfile x) (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := by
  exact ProofsB.fixed_finite_proof M hM P hP

/-- **Analytic theorem (smooth distribution, `eq:fixed-inf`,
TeX 2499–2506).**  There are a probability law `L` of `C^∞` rapidly
decreasing data (all data satisfying `IsSmoothFixedDatum T` a.e.), some
`c, C, T > 0`, and a threshold such that, for both choices of `Q_t` and all
sufficiently large `N`,
`sup_{T/2 ≤ t ≤ T} E_{f₀} F_t {Λ_t ≤ c L_N} ≤ C e^{-c L_N}`
with `L_N = log N / log(2 + log N)`. -/
theorem theorem_fixed_distribution :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c * fixedLN N) ≤
          C * Real.exp (-(c * fixedLN N)) := by
  exact ProofsB.fixed_distribution_proof

end RieszChaos
