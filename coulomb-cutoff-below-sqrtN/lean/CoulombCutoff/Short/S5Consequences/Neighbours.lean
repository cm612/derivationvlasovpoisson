module

public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S3Product.Parameter
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Remark 6, first half: neighbours and the sum `∑_{i<j} H_ij ≲ N² r³`

Realises the estimate "Under the product law `E ∑_{i<j} H_ij ≲ N² r³` by `eq:bounds`. With
parameter `A` all velocities are `O_A(p)` and each particle has `O_A(N r³ + p)` neighbours by
Bernstein. Since `p³ = o(N² ε³)`, `eq:disjoint` gives `∑_{i<j} H_ij ≲_A N² r³` with parameter
`A`. The same expectation bound follows for the actual particles by transfer, using
Cauchy-Schwarz and `|V_i(t)| ≤ |V_i(0)| + C_T ε⁻²` on the exception" (rev4 L768-781, R4.5.2,
Q12; node A.S5.6).

Lean form: `pairH`, `pairSum` define `H_ij = (1 + |v_i| + |v_j|) 1_{|x_i - x_j| ≤ 2r}` and
`∑_{i<j} H_ij`; `velocity_param_le`, `neighbour_count_param_le`, `neighbour_sum_param_le` are the
three product-law statements with parameter `A` (`ParamExceptional`), in the order of the proof;
`neighbour_sum_le` is the expectation bound for the interacting particles at a fixed time.
Routes: Bernstein (A.I6.1, `bernstein_sum_le_param`) for the velocities (exponential moment of
`f_t`) and for the neighbour counts (conditional on the row centre); `disjoint_tuples_bound`
(A.S3.1) with `r = 2` for the pair sum, with `p³ = N^{21/50} = o(N² ε³) = N^{47/100}`;
A.S5.1 and the deterministic bound `|V_i(t)| ≤ |V_i(0)| + C_T ε⁻²` for the transfer.
Differs from the paper: for all `r ∈ [ε, 1]` simultaneously with one exceptional set per `r`
(the statement is for each fixed `r`); `N₀`, `C_A` depend on `A, c', C` only; the expectation is
a `lintegral`; the field/decay bounds are the bundle `VPBounds` (`eq:bounds`, A.S2.1).

Main declarations: `pairH`, `pairSum`, `velocity_param_le`, `neighbour_count_param_le`,
`neighbour_sum_param_le`, `neighbour_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `H_ij = (1 + |v_i| + |v_j|) 1_{|x_i - x_j| ≤ 2r}` (rev4 L772; A.S5.6). -/
noncomputable def pairH {N : ℕ} (r : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  (1 + ‖(Z i).2‖ + ‖(Z j).2‖) * if ‖(Z i).1 - (Z j).1‖ ≤ 2 * r then 1 else 0

/-- `∑_{i<j} H_ij` (rev4 L773; A.S5.6). -/
noncomputable def pairSum {N : ℕ} (r : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairH r Z i j

/-- Velocities are `O_A(p)` with parameter `A` under the product law (Bernstein; A.S5.6). -/
theorem velocity_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ParamExceptional A N (vlasovMeasure f t) {Z | ∃ i, C_A * pScale N < ‖(Z i).2‖} := by
  sorry

/-- Each particle has `O_A(N r³ + p)` neighbours within `2r`, with parameter `A`, for
`r ∈ [ε, 1]` (Bernstein conditionally on the row centre; A.S5.6). -/
theorem neighbour_count_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ∀ r ∈ Set.Icc (shortCutoff N) 1,
          ParamExceptional A N (vlasovMeasure f t)
            {Z | ∃ i : Fin N, C_A * ((N : ℝ) * r ^ 3 + pScale N) <
              ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r)).card : ℝ)} := by
  sorry

/-- **Remark 6 (a), product law with parameter `A`** (rev4 L773-777; A.S5.6): for
`r ∈ [ε, 1]`, `∑_{i<j} H_ij ≤ C_A N² r³` outside a set of mass `≤ e^{-A p}`. -/
theorem neighbour_sum_param_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
        ∀ r ∈ Set.Icc (shortCutoff N) 1,
          ParamExceptional A N (vlasovMeasure f t)
            {Z | C_A * ((N : ℝ) ^ 2 * r ^ 3) < pairSum r Z} := by
  sorry

/-- **Remark 6 (a), interacting particles** (rev4 L777-780; A.S5.6): for `r ∈ [ε, 1]` and
`t ∈ [0, T]`, `E ∑_{i<j} H_ij(Z(t)) ≲_T N² r³`, with `C` depending only on `ω, T, c, M, B`. -/
theorem neighbour_sum_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ r ∈ Set.Icc (shortCutoff N) 1,
            ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀)) ∂(initialLaw fin N) ≤
              ENNReal.ofReal (C * ((N : ℝ) ^ 2 * r ^ 3)) := by
  sorry

end CoulombCutoff
