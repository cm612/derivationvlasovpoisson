module
public import ThermalChaos.Paths.Compare
public import ThermalChaos.Paths.Sharp.DoubleIntegral
public import ThermalChaos.Paths.Sharp.Probability
public import ThermalChaos.Paths.Sharp.ConeAssembly

/-! Gate E2b, block T.  T5: sharpness of the order `N^{-1/3}` (TeX L827-847, `rem:sharp`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- T5a (TeX L830-841): the mean force error is of exact order `ℓ = N^{-1/3}`: `E_Q Y_q ≥ c ℓ` for an
equilibrium density (positive and bounded below on a fixed ball, uniformly: `equilibrium_regular`,
`potential_bounds`; in the trap the lower bound is `c e^{-βω²|x|²/2}` with `c = c(β, ω, Cρ)`).
Proof route: restrict `X_i` to a smaller ball; for `ℓ` small exactly one other index lies in
`ℓ ≤ r_ij ≤ 2ℓ` with probability bounded below (annulus mass `≍ 1/N`, binomial); conditioning on this
index and all other marks, its law is `ρ` restricted to the annulus; two opposite cones of the annulus
each have conditional probability bounded below; the two sets of possible force contributions
`q ∇G` are separated by `≥ c q/ℓ² = c ℓ` (Coulomb singularity; periodic correction `O(q)`), so against any
residual vector one of them has norm `≥ c ℓ/2` (triangle inequality).  Holtsmark is context only. -/
theorem force_mean_lower (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ENNReal.ofReal (c * (N:ℝ)^(-(1/3 : ℝ))) ≤
          ∫⁻ X, ENNReal.ofReal (Yforce g ρ (q N) X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  exact PathsProofs.force_mean_lower_proof g hg s β Cρ hβ hCρ

/-- T5b (TeX L843-846): deterministic double integration:
`∫_0^T Y_0(X(t)) dt ≤ (1 + T² Lip/2) q Σ_i ∫_0^T |V̇_i - E(X̄_i)| dt`, for a trajectory alive on `[0,T]`,
where `Lip` is any Lipschitz constant of `E` and the reference starts at the same initial point
(`X - X̄ = ∫_0^t ∫_0^u (V̇ - E(X̄))`, so `|X - X̄|(t) ≤ t ∫_0^T |V̇ - E(X̄)|` and
`∫_0^T Lip |X - X̄| ≤ Lip (T²/2) ∫_0^T |V̇ - E(X̄)|`).  The right-hand integral is the second term
of `pathError`, written out explicitly. -/
theorem force_double_integration (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (Lip : ℝ) (hLip : ∀ x y : Pos, ‖E g s ρ x - E g s ρ y‖ ≤ Lip * ‖x - y‖)
    (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (hT : 0 < T) (Z : Config g N) (hs : survives g s T Z) :
    (∫ t in Icc 0 T, Yforce g ρ 0 (configPos (liveFlow g s t Z))) ≤
      (1 + T^2 * Lip / 2) * (q N * ∑ i,
        ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
          E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
  exact PathsProofs.force_double_integration_proof g hg s β Cρ hβ hCρ ρ heq Lip hLip N hN T hT Z hs

/-- T5c (TeX L842-847): the lower bound with the same probability estimate: with probability
`≥ 1 - C N^{-α}` the path is alive and `pathError ≥ c N^{-1/3}`; stated as the bound on the
probability of the event "alive with `pathError < c N^{-1/3}`" so that `pathError` is only read on alive
paths (the failure before `T` is the separate event `pathBad`).
Proof route: `force_mean_lower`, `force_integral_close` with `θ = c/2` (smaller tolerance, same `C N^{-5/12}` error), `force_double_integration`
and `gronwall_comparison` (the latter's second term is `∫|V̇ - E(X̄)|`). -/
theorem paths_sharp (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N
          {Z | survives g s T Z ∧ pathError g s ρ T Z < c * (N:ℝ)^(-(1/3 : ℝ))} ≤
            ENNReal.ofReal (C * (N:ℝ)^(-α)) := by
  exact PathsProofs.paths_sharp_of g hg s β Cρ a hβ hCρ hrow A hA hloss T hT
    (PathsProofs.positionTransfer_of_velocity g hg s β Cρ a hβ hCρ hrow.1 hrow.2.1)
    (PathsProofs.forceTransferL2_of_l2_bound g hg s β Cρ a hβ hCρ hrow)
    (force_mean_lower g hg s β Cρ hβ hCρ)

end ThermalChaos
