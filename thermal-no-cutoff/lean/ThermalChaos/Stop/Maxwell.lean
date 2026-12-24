module
public import ThermalChaos.Stop.Velocity.Assembly
public import ThermalChaos.Stop.Transfer.Maxwell
public import ThermalChaos.Stop.Transfer

/-! Gate E2b, block A.  A5: integration in the relative velocity (TeX L551-580). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- A5a, `eq:maxwell` (TeX L553-563): for `S ≥ 1`, `p ∈ {0,1}` and either sign,
`e^{σβ(S-1)} ∫_{|w|²/4 > σS-1} |w|^p (β/4π)^{3/2} e^{-β|w|²/4} dw ≤ C S^{(1+p)/2}`, `C = C(β)`.
Proof route: polar coordinates and `u = |w|²/4 - (S-1)` (attraction: the exponential prefactor
cancels `e^{-β(S-1)}`, leaving `∫_0^∞ C (u+S-1)^{(1+p)/2} e^{-βu} du ≤ C S^{(1+p)/2}` since
`(u+S-1)^{κ} ≤ (u+1)^κ S^κ`); repulsion: prefactor `e^{-β(S-1)} ≤ 1` and the full Gaussian
moment is finite.  Lebesgue integral on `Pos = ℝ³` in `ℝ≥0∞`. -/
theorem maxwell_integral (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Sign) (S : ℝ), 1 ≤ S → ∀ p : ℕ, p ≤ 1 →
      ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) *
        ∫⁻ w in {w : Pos | s.val * S - 1 < ‖w‖^2 / 4},
          ENNReal.ofReal (‖w‖^p * (β / (4 * Real.pi))^(3/2 : ℝ) * Real.exp (-β * ‖w‖^2 / 4)) ≤
      ENNReal.ofReal (C * S^(((1:ℝ) + p) / 2)) :=
  StopProofs.maxwell_integral_proof β hβ

/-- A5b, `eq:position` and `eq:speed` (TeX L564-580).  For measurable `Y ≥ 0` of positions and
every measurable field `d(X) ∈ ℝ^{3N}` (not depending on velocities):
`E_{M,t} Y ≤ C e^{β(M+K(t))} E_Q[1_{≤ one pair within 2q} P S^{1/2} Y]` and
`E_{M,t}(|d·V| Y) ≤ C e^{β(M+K(t))} E_Q[1_{≤ one pair within 2q} P S |d| Y]`,
`C = C(β, g, Cρ)`; the right sides are `ℝ≥0∞` integrals against the position law `μ^{⊗N}`.
Proof route: `transfer_estimate`; on `𝒰` (`InstRestr`) `J = S - 1`; if `S > 1` there is a unique pair
at distance `< q`, the relative velocity `w` is Gaussian `N(0, 2/β)` independent of the centre of mass
and of the orthogonal coordinates (rotation partitioned by index, no conditioning on a random pair
before it is determined by positions), the restriction `e_ij > -1` is `|w|²/4 > σS - 1`;
`maxwell_integral` with `p = 0` (position) / `p ≤ 1` (speed, using
`E[|d·V| | X, w] ≤ C|d|(1+|w|)`, no norm of all velocities); if `S = 1` integrate `V` freely.
Differences from the paper: the retained position restriction is explicit; the bound for `|d·V|`
is uniform in `N` because only one Gaussian direction is coupled to `w`. -/
theorem velocity_integration (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A →
      ∀ t : ℝ, 0 ≤ t →
      (∀ Y : (Fin N → Position g) → ℝ≥0∞, Measurable Y →
        stoppedExpect g s β a ρ M A N t (fun Z => Y (configPos Z)) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
              (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X
              ∂(Measure.pi fun _ : Fin N => mu g ρ)) ∧
      (∀ (Y : (Fin N → Position g) → ℝ≥0∞) (d : (Fin N → Position g) → Fin N → Pos),
        Measurable Y → Measurable d →
        stoppedExpect g s β a ρ M A N t
            (fun Z => ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| *
              Y (configPos Z)) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
              (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
                Real.sqrt (∑ i, ‖d X i‖^2)) * Y X) X
              ∂(Measure.pi fun _ : Fin N => mu g ρ)) :=
  StopProofs.velocity_integration_proof g hg s β Cρ hβ hCρ

end ThermalChaos
