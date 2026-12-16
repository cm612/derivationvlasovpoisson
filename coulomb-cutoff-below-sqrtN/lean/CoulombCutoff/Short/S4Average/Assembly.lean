module

public import CoulombCutoff.Short.S4Average.Translation
public import CoulombCutoff.Short.S4Average.Pairs
public import CoulombCutoff.Short.S4Average.TimeChange
public import CoulombCutoff.Short.S4Average.WeightDeriv
public import CoulombCutoff.Short.S4Average.LongSum
public import CoulombCutoff.Short.S4Average.Restrict
public import CoulombCutoff.Short.S4Average.Last
public import CoulombCutoff.Short.S4Average.Exponents
public import CoulombCutoff.Short.S4Average.Visits
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S4Average.VisitH

/-!
# Assembly: proof of Proposition 3

Realises the last paragraph of §4 (rev4 L739-746; node A.S4.23; R4.4.18): "Combining `eq:pairs`,
`eq:translation` and `eq:weights` gives `eq:fixed`.  The derivatives are understood almost
everywhere.  The core is Lipschitz, and translation of the integrals along characteristics gives
local Lipschitz continuity also in time.  The same formulas give polynomial bounds on `𝔇_N P` for
velocities bounded by `N²`.  The flow preserves volume, so these identities hold along almost every
trajectory for almost every time."
Lean form: `averaging_core` is the three clauses of `FixedTimeEstimate` (S2Log/FixedTime.lean) for
the explicit `P = AvgCtx.Pfixed` of `eq:weights`, for a context `c` fitting the data bounds
`(c', C)` of `eq:bounds`; the constant `C₂₃` (the `C` of `eq:fixed`) and the exponent `κ` depend on
`χ, ω, T, c', C, Ψ` only.  `fixed_time_of_averaging` is `FixedTimeEstimate` (Proposition 3): it
instantiates `averaging_core` with `vp_bounds_holds` (A.S2.1: `c', C` from `ω, T, c, M, B`),
`exists_vlasovCharacteristic` (A.I4.1) and `exists_cutoffProfile`.
The proof of `averaging_core` combines `pairs_bound`, `DN_primitive_eq`, `time_change_rows`,
`DN_weight_le` with `DN_weight_eq_zero` and `long_sum_le` (product `N^{0.474} N^{-0.485} → 0`, only
`O(p)` labels contribute: `goodSet_exists`), `restrict_good_cost`, `last_sum_le`, `force_sq_sum_le`
(`m (pM)² = o(1)`), the splitting `K_ε = K^τ + (K_ε - K^τ)` (`UQ_add`), and A.I2.4, A.I2.2
(volume preservation) for the a.e. identities.
Differs from the paper: (i) the clause "derivative of `P` exists and `|𝓡 - 𝔇_N P| ≤ C A p`" is
part of `FixedTimeBad`, so points where the derivative fails to exist are in the bad set;
(ii) NAME: the theorem is `fixed_time_of_averaging`; the placeholder `fixed_time_holds` of
`S2Log/FixedTime.lean` has been deleted (REVIEW_FINDINGS F17).

Main declarations: `averaging_core`, `fixed_time_of_averaging`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **The three clauses of Proposition 3 for `P = Pfixed`** (A.S4.23; R4.4.18). -/
theorem averaging_core :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₂₃ κ : ℝ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      (∀ N : ℕ, LocallyLipschitzOn (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ)
        (fun q : ℝ × Config N => c.Pfixed N q.1 q.2)) ∧
      (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
        ∀ d : ℝ, HasDNDerivAt Φ (c.Pfixed N) t Z d → |d| ≤ (N : ℝ) ^ κ) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)
                (FixedTimeBad c.ψ ω c.f Φ (c.Pfixed N) C₂₃ A δ t) ≤
              ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
  sorry

/-- **Proposition 3 from the averaging** (`prop:fixed`, `eq:fixed`; A.S4.23; A.S2.8):
`FixedTimeEstimate`, assembled from `eq:pairs`, `eq:translation`, `eq:weights`, `eq:last`. -/
theorem fixed_time_of_averaging : FixedTimeEstimate := by
  sorry

end CoulombCutoff
