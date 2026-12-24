module
public import ThermalChaos.Stop.Transfer.Assembly
public import ThermalChaos.Stop.Definition

/-! Gate E2b, block A.  A4: transfer to the stationary product law (TeX L537-550, `eq:transfer`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- A4, `eq:transfer` (TeX L537-550): for every measurable `Y ≥ 0` on live states,
`E_{M,t} Y ≤ C e^{β(M+K(t))} E_Q[1_𝒰 P e^{σβJ} Y]`, with `C` depending only on `(g, β, Cρ)`
(not on `a`, `ρ`, `N`, `M`, `A`, `t`).  Both integrals are in `ℝ≥0∞`; the right side is an integral
against `initialLaw` over live configurations, i.e. `E_Q` of a function of positions and velocities.
Proof route: on `{t < τ_M}` the flow is defined (`stopTime_facts` 1) and injective, volume preserving
(`flow_volume`), so `sublaw_density` (F3) gives the image of `initialLaw.restrict {t<τ}` as
`likelihoodFactor` times `initialLaw` on the image; there `|B(0)| ≤ M`, `|L(t)| < K(t)`,
`R ≤ 100`, `𝒰` holds (conditions (i)-(iii) not yet violated); by `split_decomposition` (A1)
`σβ B(Y) ≤ βK(t) + σβ D + σβ J + βC` and `-σβ B(Z(0)) ≤ βM`, whence the factor `P e^{σβJ}`.
No invariance of a probability measure is used, `ρ` enters only through `Equilibrium`.
Differences from the paper: the change of variables is stated with `likelihoodFactor`
(`exp(σβ(B(flow)-B(init)))`), which is exactly `eq:ratio`; `M ≥ 1`, `A ≥ 0` arbitrary. -/
theorem transfer_estimate (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A →
      ∀ t : ℝ, 0 ≤ t → ∀ Φ : Config g N → ℝ≥0∞, Measurable Φ →
        stoppedExpect g s β a ρ M A N t Φ ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ Y, Set.indicator {Y | InstRestr g s Y}
              (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
                Real.exp (s.val * β * Jlive g Y)) * Φ Y) Y ∂initialLaw g β ρ N :=
  StopProofs.transfer_estimate_proof g hg s β Cρ hβ hCρ

end ThermalChaos
