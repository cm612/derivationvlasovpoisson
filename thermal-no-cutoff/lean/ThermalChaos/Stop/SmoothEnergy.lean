module
public import ThermalChaos.Stop.Flux

/-! Gate E2b, block A.  A10: the smooth energy `L` (TeX L664-701). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- The potential of the smooth part, `U_s(x) = ∫ smoothGreen(x - y) dμ(y)`, as a function on `Pos`. -/
noncomputable def smoothRowPotential (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) (x : Pos) : ℝ :=
  ∫ y, smoothGreen g a (x - y.val) ∂mu g ρ

/-- `d_i := q Σ_{j≠i} ∇_1 g°(X_i, X_j)` with `g° = (smoothGreen)°`, i.e. the gradient of
`smoothGreen(x-y)` minus the gradient of `U_s` at `x = X_i` (TeX L664-665). -/
noncomputable def dLvec (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) (i : Fin N) : Pos :=
  q N • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    (gradient (smoothGreen g a) ((X i).val - (X j).val) -
      gradient (smoothRowPotential g a ρ) (X i).val)

/-- `L̇ = d · V` on a live state. -/
noncomputable def Ldot (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (Y : Config g N) : ℝ :=
  ∑ i, inner ℝ (dLvec g a ρ (configPos Y) i) (Y i).2

/-- `L` evaluated on a lifted configuration (positions wrapped to the cell; `L` is periodic). -/
noncomputable def LvalLift (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Y : LiftConfig N) : ℝ :=
  Lval g a ρ (fun i => wrap g (Y i).1)

/-- A10a (TeX L664): the derivative of `L` along the flow is `d·V`.
Proof route: `green_split` (smoothGreen is `C^∞`, even, so `∇ smoothGreen` odd), `local_particle_flow`,
differentiation under the integral for `U_s` (bounded derivatives of `smoothGreen`, `ρ` bounded). -/
theorem L_derivative (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) (t : ℝ) (ht : 0 ≤ t) (hs : survives g s t Z) :
    HasDerivWithinAt (fun u => LvalLift g a ρ (liveLift g s u Z))
      (Ldot g a ρ (liveFlow g s t Z)) (Ici t) t := by
  sorry

/-- A10b (TeX L666-675): moments of the gradient of `L` under `Q`.
(1) Hoeffding for each row (summands centred, independent given `X_i`, bounded by `C q`):
`E exp(c N |d_i|²) ≤ C`; (2) by Jensen over `i`, `E exp(c |d|²) ≤ C`, and with the conditional Gaussian
velocities (variance `1/β`) `E exp(c |L̇|) ≤ C` under the full initial law; (3) for two prescribed
positions (explicit product integral over `markedLaw`, arbitrary marks): `E[|d|² ∣ X_i, X_j] ≤ C`
(each component conditioned on `X_ℓ` leaves at most two prescribed summands of size `C q`
besides a centred sum of variance `O(q)`).  Constants depend on `(g, β, Cρ, a)`, not on `ρ`.
Proof route: `green_split` (`‖∇ smoothGreen‖ ≤ C_a`), Hoeffding's inequality (to be proved; Mathlib
`ProbabilityTheory` sub-Gaussian machinery or direct mgf of bounded centred variables, no cited theorem
assumed). -/
theorem L_gradient_moments (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (∀ i : Fin N, ∫⁻ X, ENNReal.ofReal (Real.exp (c * N * ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C) ∧
      (∫⁻ X, ENNReal.ofReal (Real.exp (c * ∑ i, ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C) ∧
      (∫⁻ Z, ENNReal.ofReal (Real.exp (c * |Ldot g a ρ Z|)) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal C) ∧
      (∀ x : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (∑ i, ‖dLvec g a ρ X i‖^2) ∂markedLaw g ρ 2 x ≤ ENNReal.ofReal C) := by
  sorry

/-- A10c (TeX L677-683): if `|L|` reaches `K` at `τ_M ∈ (0,T]`, then
`M ≤ ∫_0^{τ_M} |L̇| 1_{|L̇| > A K(t)} dt`, by subtracting `∫_0^{τ_M} A K(t) dt = K(τ_M) - 2M` from the
required variation `K(τ_M) - M`.  Deterministic, for every `A ≥ 0`, `M ≥ 0`.
Proof route: `L_derivative` (so `u ↦ L(u)` is `C¹` along the live path, `|L(τ)| - |L(0)| ≤ ∫|L̇|`),
`InitGood` gives `|L(0)| ≤ M`, `∫_0^τ A·2Me^{Au} du = 2M(e^{Aτ}-1)`. -/
theorem L_exit_variation (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∀ Z ∈ exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧
        ENNReal.ofReal M ≤ ∫⁻ u in Icc 0 t,
          Set.indicator {u | A * Kfun M A u < |Ldot g a ρ (liveFlow g s u Z)|}
            (fun u => ENNReal.ofReal |Ldot g a ρ (liveFlow g s u Z)|) u := by
  sorry

/-- A10d (TeX L684-690): `A` is fixed large, independent of `M` and `T`.  On `{J = 0}` the stopped
expectation of `|L̇| 1_{|L̇| > A K(t)}` is `≤ C e^{-K(t)}` for every `A ≥ A₀`, `M ≥ 1`, `t ≥ 0`.
Proof route: `transfer_estimate` (`e^{β(M+K)}` with `M ≤ K/2`), Cauchy-Schwarz against `‖P‖_{L²}`
(`RowEstimate (1)` with `k = 0`, `λ = 2σβ`) and the tail `Q(|L̇| > A K) ≤ C e^{-c A K}` of
`L_gradient_moments (2)`; choose `A₀` with `c A₀ ≥ 2β + 1`. -/
theorem Ldot_tail_noJump (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ A₀ C : ℝ, 0 ≤ A₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ A : ℝ, A₀ ≤ A → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t
          (fun Y => Set.indicator {Y | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
            (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) ≤
          ENNReal.ofReal (C * Real.exp (-Kfun M A t)) := by
  sorry

/-- A10e (TeX L691-697): on `{J > 0}` drop the derivative restriction:
`E_{M,t}(|L̇| 1_{J>0}) ≤ C e^{β(M+K(t))}/N`.
Proof route: `velocity_integration` (speed, `d = dLvec`) gives
`C e^{β(M+K)} Σ_{i<j} E_Q[P |d| 1_{r_ij<q} q/r_ij]`; Cauchy-Schwarz conditional on `X_i, X_j`
(explicit `markedLaw` with `k = 2`), `RowEstimate (1)` and `L_gradient_moments (3)`; the pair integral
`∫_{|x|<q} q/|x| dx = O(q³)`, `N² q³ = 1/N`. -/
theorem Ldot_jump (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t
          (fun Y => Set.indicator {Y | 0 < Jlive g Y}
            (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) / N) := by
  sorry

/-- A10f (TeX L677-697, summing): exit through (i) by `|L|` reaching `K`: for `A ≥ A₀`,
`P ≤ C e^{-cM} + C(1+T) e^{C M e^{AT}}/N` with `c, C` independent of `T`
(`∫_0^∞ e^{-K(t)} dt ≤ C e^{-2M}`; the second term from `Ldot_jump` integrated over `[0,T]`).
Proof route: `L_exit_variation`, Markov (`M ≥ 1`), Tonelli, `Ldot_tail_noJump` and `Ldot_jump`;
`e^{β(M + K(t))} ≤ e^{3βM e^{AT}}` on `[0,T]`. -/
theorem L_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ A₀ c : ℝ, 0 ≤ A₀ ∧ 0 < c ∧ ∀ A : ℝ, A₀ ≤ A →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
        Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
          initialLaw g β ρ N (exitEvent g s a ρ M A T N
              (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|)) ≤
            ENNReal.ofReal (C * Real.exp (-c * M) + timeWeight C M A T / N) := by
  sorry

end ThermalChaos
