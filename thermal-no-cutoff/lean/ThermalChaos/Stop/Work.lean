module
public import ThermalChaos.Stop.Moments

/-! Gate E2b, block A.  A7: work of the other particles, exit through (iii) (TeX L602-636). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- The vector `x` of the paper (`|x| = r`): `X_i - X_j` itself in the trap, its nearest lattice
representative on the torus.  Satisfies `‖relVec g x‖ = distance g x 0`. -/
noncomputable def relVec (g : Geometry) (x : Pos) : Pos :=
  match g with
  | .torus => nearRepresentative x
  | .trap _ => x

/-- Relative energy of a lifted state `e = |w|²/4 - σ q / r`, `r` the periodic distance. -/
noncomputable def liftEnergy (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N)
    (i j : Fin N) : ℝ :=
  ‖(Y i).2 - (Y j).2‖^2 / 4 - s.val * q N / distance g (Y i).1 (Y j).1

/-- `F_ij := (a_i - a_j) + 2σ q r^{-3} x` so that `ẇ_ij = -2σ q x/r³ + F_ij` (TeX L604-607),
`w_ij = V_i - V_j`, `a_i` the acceleration of particle `i`. -/
noncomputable def relForce (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N)
    (i j : Fin N) : Pos :=
  particleAcceleration g s Y i - particleAcceleration g s Y j +
    ((2 * s.val * q N) / (distance g (Y i).1 (Y j).1)^3) • relVec g ((Y i).1 - (Y j).1)

/-- The work density `Σ_{i<j} 1_{r_ij ≤ 2q} |w_ij| |F_ij|` of a live state (TeX L611-612). -/
noncomputable def workDensity (g : Geometry) (s : Sign) {N : ℕ} (Y : Config g N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    if pairDist g (configPos Y) i j ≤ 2 * q N then
      ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ * ‖relForce g s (fun l => lift g (Y l)) i j‖)
    else 0

/-- A7a (TeX L608-609): bound on the non-singular part of the relative force for a close pair:
`|F_ij| ≤ C (1 + q Σ_{ℓ≠i,j} (r_iℓ^{-2} + r_jℓ^{-2}))` when `r_ij ≤ 2q`.
Proof route: `green_bounds` (smooth periodic correction to `1/r` near the origin: `∇G(x) = -x/r³ +
∇h(x)` with `h` smooth, `‖∇h‖` bounded for `r ≤ R`, torus uses `relVec`); the far terms
`|∇G(X_i-X_ℓ)| ≤ C(1+r_iℓ^{-2})`; `‖∇W(X_i) - ∇W(X_j)‖ = ω²|X_i-X_j| ≤ 2ω²q`.  For `N ≥ N₀`
(`2q < R`, the radius of `TorusGreenSpec.singular`).  Positive distances (`distinct`) assumed. -/
theorem relForce_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Y : LiftConfig N, distinct g Y →
      ∀ i j : Fin N, i ≠ j → distance g (Y i).1 (Y j).1 ≤ 2 * q N →
        ‖relForce g s Y i j‖ ≤ C * (1 + q N * ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j),
          (distance g (Y i).1 (Y l).1 ^ (-2 : ℝ) + distance g (Y j).1 (Y l).1 ^ (-2 : ℝ))) := by
  sorry

/-- A7b (TeX L604-606): `ė_ij = ½ w_ij · F_ij` along the live lift, for a close pair (so the
periodic distance is smooth).  One-sided derivative at every alive time `t ≥ 0`. -/
theorem relEnergy_deriv (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      survives g s t Z → ∀ i j : Fin N, i ≠ j →
        distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 ≤ 2 * q N →
        HasDerivWithinAt (fun u => liftEnergy g s (liveLift g s u Z) i j)
          ((1/2 : ℝ) * inner ℝ ((liveLift g s t Z i).2 - (liveLift g s t Z j).2)
            (relForce g s (liveLift g s t Z) i j)) (Ici t) t := by
  sorry

/-- A7c, `eq:work` (TeX L608-622): `∫_0^T E_{M,t} Σ_{i<j} 1_{r_ij ≤ 2q} |w_ij||F_ij| dt ≤
C(1+T) e^{C M e^{AT}} N² q³` (the paper's `C_T e^{C_T M} N² q³`, time dependence made explicit as in
TeX L752-753).  `A ≥ 0` arbitrary, `C` depends on `A` but not on `T`, `M`, `N`, `ρ`.
Proof route: `velocity_integration` (speed bound, componentwise, with the restriction that no other
pair lies within `2q`, so `S = max(1,q/r_ij)`), `relForce_bound`, `RowEstimate (1)` with `X_i, X_j, X_ℓ`
fixed (`k=3`), `∫ r_iℓ^{-2} dμ(X_ℓ) ≤ C` (`ρ ≤ Cρ`), and the visiting pair integral
`C ∫_0^{2q} (1+q/r) r² dr ≤ C q³` (`marked_bound` for the pair with `k = 2`).  `e^{β K(t)} ≤ e^{2βMe^{AT}}`.
No estimate of the duration of an encounter is needed. -/
theorem work_estimate (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^2 * (q N)^3) := by
  sorry

/-- A7d (TeX L624-630): deterministic work lower bound on an exit through (iii).  Only attraction can
cause (iii), then `r_ij ≤ q`; at the last entry of the pair into `r ≤ 2q` the relative energy was
`≥ -1/2` (indeed `e ≥ -1/2` on `r = 2q`), and `ė = ½ w·F`, so
`∫ 1_{r ≤ 2q}|w||F| ≥ 1` up to the exit time.  Holds for every initial datum with `InitGood`
(`r_ij(0) > 4q`, so the pair enters `r ≤ 2q` from outside). -/
theorem lowEnergy_work (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g → ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (M A T : ℝ) (Z : Config g N),
      Z ∈ exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧
          1 ≤ ∫⁻ u in Icc 0 t, workDensity g s (liveFlow g s u Z) := by
  sorry

/-- A7e (TeX L631-636): the probability of exit through (iii) is `≤ C(1+T) e^{C M e^{AT}}/N`
(`N² q³ = 1/N`).  Proof route: `lowEnergy_work` and Markov's inequality, Tonelli to exchange `∫ dt`
and `E`, restriction `t < τ_M` is `stoppedExpect`, then `work_estimate`. -/
theorem lowEnergy_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y)) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  sorry

end ThermalChaos
