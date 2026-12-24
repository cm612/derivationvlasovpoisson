module
public import ThermalChaos.Paths.Force
public import ThermalChaos.Paths.Transfer.RootInterface
public import ThermalChaos.Paths.Compare.Probability
public import ThermalChaos.Paths.Defs

/-! Gate E2b, block T.  T3 (transfer of the force error, TeX L804-815) and T4 (comparison of
trajectories, `eq:paths`, TeX L817-825).  The reference trajectory starts at the same initial
point as the particle (coupling at time `0`, no common noise); distances are periodic; `pathError`
is only evaluated on alive paths (hypothesis `survives g s T Z`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- T3a, `eq:error` (TeX L804-815): uniformly for `t ≤ T`,
`E[1_𝒢 |Y_0(X(t)) - E_Q Y_q|] ≤ C_T N^{1/12}(N^{-1/2} + ∫_0^q (q/r)^{1/2} dr) ≤ C_T N^{-5/12}`.
`𝒢 = 𝒢_{M_*}` is the common event of A12a, `κ` below a threshold; either sign (the stopping argument
is sign-independent, TeX L449 and L773).
Proof route: `𝒢 ⊆ {t < τ_{M_*}}`; split `|Y_0 - E Y_q| ≤ |Y_q - E Y_q| + |Y_0 - Y_q|`;
first term: `velocity_integration` (position estimate) and Cauchy-Schwarz with `l2_bound`
(`‖P S^{1/2}‖₂ ≤ ‖P S‖₂`) and `force_variance` (`√(C/N) = C N^{-1/2}`); second term: force on `r < q`,
`marked_bound` with `p = 1/2` and two prescribed positions, `∫_0^q (q/r)^{1/2} r² dr` times `N²`:
`C q`; the factor `e^{C_T M_*} ≤ N^{1/12}` from the choice of `κ`; `N^{1/12}(N^{-1/2} + N^{-1}) ≤ C N^{-5/12}`. -/
theorem force_error_transfer (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ t ∈ Icc 0 T,
          ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
            ENNReal.ofReal |Yforce g ρ 0 (configPos (liveFlow g s t Z)) -
              ∫ X, Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N => mu g ρ)| ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * (N:ℝ)^(-(5/12 : ℝ))) := by
  exact PathsProofs.force_error_transfer_of g hg s β Cρ a hβ hCρ hrow A hA T hT
    (PathsProofs.positionTransfer_of_velocity g hg s β Cρ a hβ hCρ hrow.1 hrow.2.1)
    (PathsProofs.forceTransferL2_of_l2_bound g hg s β Cρ a hβ hCρ hrow)

/-- T3b (TeX L816-817): on `𝒢`, `∫_0^T Y_0(X(t)) dt` differs from `T E_Q Y_q` by at most `θ T ℓ`
(`θ > 0` arbitrary, the constants depend on `θ`; `θ = 1` is the paper, `θ = c/2` is used in T5),
`ℓ = N^{-1/3}`, except on a set of probability `≤ C_T N^{-α}` ("decreasing `α` if needed"; the set
includes `𝒢ᶜ`).  Proof route: `force_error_transfer` integrated in `t` (Tonelli), Markov at tolerance
`T ℓ` (`C_T N^{-5/12}/(T N^{-1/3}) = C N^{-1/12}`), plus `P(𝒢ᶜ)` (A12a).  On `𝒢` the path is alive on
`[0,T]`, so `t ↦ Y_0(X(t))` is continuous and the Bochner integral is genuine. -/
theorem force_integral_close (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) (θ : ℝ) (hθ : 0 < θ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N
          {Z | ¬ (Z ∈ commonLevel g s a ρ A T N (Mstar κ N) →
            |(∫ t in Icc 0 T, Yforce g ρ 0 (configPos (liveFlow g s t Z))) -
              T * ∫ X, Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N => mu g ρ)| ≤
                θ * T * (N:ℝ)^(-(1/3 : ℝ)))} ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) := by
  exact PathsProofs.force_integral_close_of g hg s β Cρ a hβ hCρ hrow A hA T hT θ hθ
    (PathsProofs.positionTransfer_of_velocity g hg s β Cρ a hβ hCρ hrow.1 hrow.2.1)
    (PathsProofs.forceTransferL2_of_l2_bound g hg s β Cρ a hβ hCρ hrow)

/-- T4a (TeX L817-825, Gronwall): deterministic comparison of the trajectories with identical initial
data, both for the live lift and the reference flow: `pathError ≤ C_T · q Σ_i ∫_0^T |V̇_i - E(X_i)| dt`,
`C_T` depending on `T` and the Lipschitz bound of `E` only (`equilibrium_regular`), not on `ρ`.
Proof route: Euclidean Gronwall on lifts (`E` is globally Lipschitz and periodic; periodic distance
≤ lift distance, `geometry_facts`; trap: direct); `δ̇ ≤ |V̇ - E(X)| + Lip |X - X̄|`, then
`∫|V̇ - E(X̄)| ≤ ∫|V̇ - E(X)| + Lip ∫ δ`.  Requires survival to `T` (no evaluation beyond lifetime),
so `pathError` is used only on alive paths. -/
theorem gronwall_comparison (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z →
        pathError g s ρ T Z ≤ C * (q N * ∑ i, forcingError g s ρ T Z i) := by
  exact PathsProofs.gronwall_comparison_proof g hg s β Cρ T hβ hCρ hT

/-- T4b (TeX L817-819): the forcing error is the force error: `q Σ_i ∫_0^T |V̇_i - E(X_i)| dt =
∫_0^T Y_0(X(t)) dt` for a trajectory alive on `[0,T]`: indeed `V̇_i - E(X_i) = σ(q Σ_{j≠i} ∇G(X_i-X_j)
- ∇U(X_i))` (the `∇W` terms cancel).  Periodicity of `∇G`, `∇U` lets one use cell representatives. -/
theorem forcing_eq_Y0 (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (T : ℝ)
    (hT : 0 < T) (Z : Config g N) (hs : survives g s T Z) :
    q N * ∑ i, forcingError g s ρ T Z i =
      ∫ t in Icc 0 T, Yforce g ρ 0 (configPos (liveFlow g s t Z)) := by
  exact PathsProofs.forcing_eq_Y0_proof g hg s Cρ hCρ ρ hρ N hN T hT Z hs

/-- T4c, `eq:paths` (TeX L196-209 and L817-825): first clause of `theo:paths`; `pathBad` includes the
failure before `T`.  Proof route: on `𝒢` (A12a; survival), `gronwall_comparison`, `forcing_eq_Y0`,
`force_integral_close` and `force_error_mean` give `pathError ≤ C_T (T E_Q Y_q + T ℓ) ≤ C_T' N^{-1/3}`
outside a set of probability `C N^{-α}`; add `P(𝒢ᶜ)`; enlarge `C` so that the threshold constant and the
probability constant coincide (`pathBad` is monotone in `C`). -/
theorem paths_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) := by
  exact PathsProofs.paths_probability_of g hg s β Cρ a hβ hCρ hrow A hA hloss T hT
    (PathsProofs.positionTransfer_of_velocity g hg s β Cρ a hβ hCρ hrow.1 hrow.2.1)
    (PathsProofs.forceTransferL2_of_l2_bound g hg s β Cρ a hβ hCρ hrow)

end ThermalChaos
