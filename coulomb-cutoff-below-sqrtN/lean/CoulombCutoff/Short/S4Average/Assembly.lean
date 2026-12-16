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
public import CoulombCutoff.Short.S4Average.Weights

/-!
# Assembly: proof of Proposition 3

Realises the last paragraph of §4 (rev4 L739-746; node A.S4.23; R4.4.18): "Combining `eq:pairs`,
`eq:translation` and `eq:weights` gives `eq:fixed`.  The derivatives are understood almost
everywhere.  The core is Lipschitz, and translation of the integrals along characteristics gives
local Lipschitz continuity also in time.  The same formulas give polynomial bounds on `𝔇_N P` for
velocities bounded by `N²`.  The flow preserves volume, so these identities hold along almost every
trajectory for almost every time."
Lean form: `averaging_core` is the three clauses of `FixedTimeEstimate` (S2Log/FixedTime.lean) for
the explicit `P = AvgCtx.Pfixed` of `eq:weights` and `Q = AvgCtx.Qfixed` (its derivative along the
flow, built from `AvgCtx.Dpair` and `DNop`; REVIEW_FINDINGS F31), for a context `c` fitting the data bounds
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
replaced by the explicit `Q` and the integral identity along a.e. trajectory (clause 2), the
bad set being `FixedTimeBad` with `Q`, covered by a measurable `G ⊆ ℝ × Config N` (clause 3);
(ii) NAME: the theorem is `fixed_time_of_averaging`; the placeholder `fixed_time_holds` of
`S2Log/FixedTime.lean` has been deleted (REVIEW_FINDINGS F17).

Main declarations: `AvgCtx.Dpair`, `DNop`, `AvgCtx.Qfixed`, `averaging_core`,
`fixed_time_of_averaging`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The explicit pair derivative `D^l_{ij} = -U_{ij}/N + B^l_{ij} + g^l_{ij}·ΔF_i + g^l_{ji}·ΔF_j`
(right-hand side of `eq:translation`; A.S4.2, A.S4.23). -/
noncomputable def AvgCtx.Dpair (c : AvgCtx) (N : ℕ) (l t : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  -(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N + c.primB N l t (Z i) (Z j)
    + inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
    + inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)

/-- The derivative `𝔇_N P (t, Z) = (∂_t + ∑_i v_i·∇_{x_i} + F_i·∇_{v_i}) P` of a function of
`(t, Z)` along the vector field of the particle system `K_ε` (`particleField`), as an explicit
`fderiv` (independent of any flow; A.S2.3, D7). -/
noncomputable def DNop (ω : ℝ) {N : ℕ} (P : ℝ → Config N → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z)
    (1, particleField (maxCutoffKernel ω (shortCutoff N)) Z)

/-- **The function `Q` of Proposition 3** (REVIEW_FINDINGS F31; notes/prop_fixed_statement.md):
`Q = ∑_{i<j} [w_i w_j D^τ_{ij} + (1 - w_i w_j) D^m_{ij} + 𝔇_N(w_i w_j) (P^τ_{ij} - P^m_{ij})]`,
the explicit derivative of `Pfixed` along the flow (`eq:translation`, `eq:weights`). -/
noncomputable def AvgCtx.Qfixed (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (c.weight N t Z i * c.weight N t Z j * c.Dpair N (tauScale N) t Z i j +
      (1 - c.weight N t Z i * c.weight N t Z j) * c.Dpair N (mScale N) t Z i j +
      DNop c.ω (fun s Y => c.weight N s Y i * c.weight N s Y j) t Z *
        (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j)))

/-- **The three clauses of Proposition 3 for `P = Pfixed`, `Q = Qfixed`** (A.S4.23; R4.4.18;
REVIEW_FINDINGS F22, F31): same clauses as `FixedTimeEstimate`, for a context fitting the data. -/
theorem averaging_core :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₂₃ κ : ℝ, ∃ N₁ : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      (∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) → |c.Qfixed N t Z| ≤ (N : ℝ) ^ κ) ∧
      (∀ N : ℕ, N₁ ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
            IntervalIntegrable (fun r => c.Qfixed N r (Φ r Z₀)) volume s t ∧
            c.Pfixed N t (Φ t Z₀) - c.Pfixed N s (Φ s Z₀) =
              ∫ r in s..t, c.Qfixed N r (Φ r Z₀)) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ G : Set (ℝ × Config N), MeasurableSet G ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
          FixedTimeBad c.ψ ω c.f (c.Pfixed N) (c.Qfixed N) C₂₃ A δ t ⊆ Prod.mk t ⁻¹' G ∧
          Measure.pi (fun _ : Fin N => vlasovMeasure c.f t) (Prod.mk t ⁻¹' G) ≤
            ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
  sorry

/-- **Proposition 3 from the averaging** (`prop:fixed`, `eq:fixed`; A.S4.23; A.S2.8):
`FixedTimeEstimate`, assembled from `eq:pairs`, `eq:translation`, `eq:weights`, `eq:last`. -/
theorem fixed_time_of_averaging : FixedTimeEstimate := by
  sorry

end CoulombCutoff
