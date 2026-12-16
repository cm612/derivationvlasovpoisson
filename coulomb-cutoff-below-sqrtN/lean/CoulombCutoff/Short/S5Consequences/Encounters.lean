module

public import CoulombCutoff.Short.S5Consequences.Traversal
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Remark 6: how often does a particle enter the cutoff region?

Realises parts (a), (b), (c) of Remark 6 of rev4 (L768-794, R4.5.2; node A.S5.5). `A_r` is the
event that some other particle comes within distance `r` of particle `i` at some time of
`[0, T]` (`encounterEvent`), for the interacting system:
* (a) for `ε ≤ r ≤ 1`, `P(A_r) ≲_T N r²`;
* (b) `P(A_{r_N}) → 0` whenever `r_N = o(N^{-1/2})`;
* (c) at the cutoff, `P(A_ε) = O_T(N^{-1/50})`.
Proof: (a) from `neighbour_sum_le` (A.S5.6) and `visit_contributes_to_H` (A.S5.7) by Markov,
summation over partners and exchangeability (`P(A_r^{(1)}) ≤ (2/N) E ∑_{i<j}[H_ij(0) + r⁻¹ ∫ H_ij]`,
`≲ (N)(r³)(1 + T/r)`); (b) by monotonicity of `A_r` in `r` (`r_N ≤ max(r_N, ε)`) and (a), as
`N max(r_N, ε)² → 0`; (c) is (a) at `r = ε`, `N ε² = N^{-1/50}`.
Part (d) (the count limit) is delivered in Stage B (D13): see `CountLimit.lean`.
Differs from the paper: the label `i` is arbitrary (paper: particle 1; exchangeability); "within
`r`" is `|x_i - x_j| ≤ r` in position space; (b) is for a fixed datum and a sequence of flows
`Φ N`, `N ≥ 2`, with `r : ℕ → ℝ`, and is stated uniformly in the label (supremum over `i : Fin N`,
REVIEW_FINDINGS F18'; the earlier clause with an arbitrary label sequence `i N` was vacuous-prone); `N ≥ 2` with enlarged constants (D6).

Main declarations: `encounterEvent`, `EncounterStatement`, `encounter_prob_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- `A_r`: some other particle comes within `r` of particle `i` at some `t ∈ [0, T]`
(rev4 L768-769; A.S5.5). -/
def encounterEvent {N : ℕ} (Φ : ℝ → Config N → Config N) (T r : ℝ) (i : Fin N) :
    Set (Config N) :=
  {Z₀ | ∃ j, j ≠ i ∧ ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ r}

/-- **Remark 6 (a), (b), (c)** (rev4 L768-791; R4.5.2; A.S5.5), clause by clause. -/
def EncounterStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ,
    -- (a) and (c): `P(A_r) ≤ C N r²` for `r ∈ [ε, 1]`, and `P(A_ε) ≤ C N^{-1/50}`
    (∃ C : ℝ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ → ∀ i : Fin N,
          (∀ r ∈ Set.Icc (shortCutoff N) 1,
            initialLaw fin N (encounterEvent Φ T r i) ≤ ENNReal.ofReal (C * (N : ℝ) * r ^ 2)) ∧
          initialLaw fin N (encounterEvent Φ T (shortCutoff N) i) ≤
            ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 50 : ℝ)))) ∧
    -- (b): `P(A_{r_N}) → 0` if `r_N = o(N^{-1/2})`
    (∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
        (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
        ∀ r : ℕ → ℝ,
          Tendsto (fun N : ℕ => Real.sqrt N * r N) atTop (𝓝 0) →
          Tendsto (fun N : ℕ => ⨆ i : Fin N, initialLaw fin N (encounterEvent (Φ N) T (r N) i))
            atTop (𝓝 0))

/-- Remark 6 (a)-(c) hold (A.S5.5). -/
theorem encounter_prob_le : EncounterStatement := by
  sorry

end CoulombCutoff
