module
public import ThermalChaos.Paths.Sharp

/-! Gate E2b, block T.  T6 (`eq:min`, TeX L849-855) and T7 (`eq:tag`, TeX L856-886): close
encounters.  All distances periodic; failure before or at `T` is part of every bad event
(`closeBad`, `taggedBad` of E2a). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- T6, `eq:min` (TeX L849-855, second clause of `theo:paths`): for `0 < δ ≤ 1` and all `N ≥ 2`,
`P(min_{i<j, t ≤ T} r_ij(t) ≤ δ/N, or failure before `T`) ≤ C_T (δ + 1/N)^α`.
Proof route: apply `crossing_estimate` at `b = δ q` (`N²b² + Nb = δ² + δ ≤ 2δ`) and add `loss_explicit`
(`closeBad` is contained in `{τ_M ≤ T}` ∪ `closeEncounter`; `τ ≤ ζ` by `stopTime_facts`, a failure
before `T` is a stop); this gives `C_T(e^{-cM} + e^{C_T M}(δ + q))`; take `M = 1 + κ' log⁺(1/(δ+q))`
with `κ' C_T < 1`; balance: `α = min(κ' c, 1 - κ' C_T)`; `N < N₀` is covered by enlarging `C` (the
right side is `≥ C N₀^{-α}`).  Either sign. -/
theorem min_distance_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤
          ENNReal.ofReal (C * (δ + (N:ℝ)⁻¹)^α) := by
  sorry

/-- `Y = (Nb)^{-1} Σ_{i≠j} 1_{r_ij ≤ 2b} |w_ij|` (TeX L871-873), on a phase configuration. -/
noncomputable def encounterSpeed (g : Geometry) (b : ℝ) {N : ℕ} (Z : Config g N) : ℝ :=
  ((N:ℝ) * b)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if pairDist g (configPos Z) i j ≤ 2 * b then ‖(Z i).2 - (Z j).2‖ else 0

/-- `Y'`: the same with `|w_ij|` replaced by one (TeX L874). -/
noncomputable def encounterCount (g : Geometry) (b : ℝ) {N : ℕ} (Z : Config g N) : ℝ :=
  ((N:ℝ) * b)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if pairDist g (configPos Z) i j ≤ 2 * b then (1 : ℝ) else 0

/-- T7a (TeX L874-880): for `0 < b ≤ N^{-1/2}` both `Y` and `Y'` have mean `≤ C N b²` and variance
`≤ C (b + N b⁴)` under `Q` (the initial product law).
Proof route: disjoint pairs are independent (variance contribution `0`); before division by `(Nb)²` the
repeated pairs contribute `O(N² b³)` and the pairs sharing one endpoint `O(N³ b⁶)` (condition on the
common endpoint, including velocity second moments, `E|w|² = 6/β`); dividing by `(Nb)²` gives
`b + N b⁴`.  Variance as `evariance` so that non-integrability would be visible.  Constant uniform in
`ρ` (only `ρ ≤ Cρ`). -/
theorem encounter_moments (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ b : ℝ, 0 < b → b ≤ (N:ℝ)^(-(1/2 : ℝ)) →
        (∫⁻ Z, ENNReal.ofReal (encounterSpeed g b Z) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * N * b^2)) ∧
        (∫⁻ Z, ENNReal.ofReal (encounterCount g b Z) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * N * b^2)) ∧
        (evariance (fun Z : Config g N => encounterSpeed g b Z) (initialLaw g β ρ N) ≤
          ENNReal.ofReal (C * (b + N * b^4))) ∧
        (evariance (fun Z : Config g N => encounterCount g b Z) (initialLaw g β ρ N) ≤
          ENNReal.ofReal (C * (b + N * b^4))) := by
  sorry

/-- T7b (TeX L881-886, second display): `E[1_𝒢 Y(Z(t))] ≤ C_T (N b² + N^{-1/6})` for `t ≤ T`,
`0 < b ≤ N^{-1/2}`; `𝒢` the common event of A12a, either sign.
Proof route: on `{J = 0}` apply `transfer_estimate` to `|Y - E_Q Y|` (`P` in `L²` by `l2_bound`,
`Cauchy-Schwarz`, `encounter_moments`); on `{J > 0}` integrate in the velocities as in
`velocity_integration` (speed bound componentwise) giving `C_T N^{1/12} E_Q[P S 1_{J>0} Y']`; subtract the
mean of `Y'` in this expression; `Q(J > 0) ≤ C N² q³ = C/N`, Cauchy-Schwarz and `l2_bound`;
`b ≤ N^{-1/2}` gives `b + N b⁴ ≤ 2 N^{-1/2}`, hence `N^{1/12}(N^{-1/4} + N^{-1/2}) ≤ C N^{-1/6}`. -/
theorem tagged_transfer (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b → b ≤ (N:ℝ)^(-(1/2 : ℝ)) →
          ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
              ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z)) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal (C * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ)))) := by
  sorry

/-- T7c, `eq:tag` (TeX L856-886, third clause of `theo:paths`): for the tagged particle `i`
and every `b > 0`, `P(min_{j≠i, t ≤ T} r_ij(t) ≤ b, or failure before `T`) ≤ C_T (N b² + N^{-α})`, all
`N ≥ 2`.  Proof route: for `b > N^{-1/2}` it is trivial (`N b² > 1`, `C ≥ 1`); for `b ≤ N^{-1/2}`: an
encounter starting outside `2b` requires relative travel `≥ b` within `r ≤ 2b`; by symmetry in the labels
`P(tagged) ≤ (1/N) Σ_{i≠j} ∫_0^T P(...)`, i.e. the time integral of `E[1_𝒢 Y]` bound `tagged_transfer`,
plus the initial probability `C N b³ ≤ C N b²`, plus `P(𝒢ᶜ)` (A12a); small `N` by enlarging `C`.
No independence of actual trajectories is used. -/
theorem tagged_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ (i : Fin N) (b : ℝ), 0 < b →
        initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
          ENNReal.ofReal (C * ((N:ℝ) * b^2 + (N:ℝ)^(-α))) := by
  sorry

end ThermalChaos
