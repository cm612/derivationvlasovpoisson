module
public import ThermalChaos.Stop.SmoothEnergy

/-! Gate E2b, block A.  A11 (row sums) and A3 (the loss estimate `eq:loss`, TeX L524-535, L703-709). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- A11a (TeX L703-704): `R` is Lipschitz along the flow: for alive times `t₁ ≤ t₂`,
`|R(X(t₂)) - R(X(t₁))| ≤ C q^{-2} ∫_{t₁}^{t₂} Σ_i |V_i| du` (a.e. `|Ṙ| ≤ C q^{-2} Σ|V_i|`).
Proof route: `split_kernel` (Lipschitz constant `C N²` of `hKernel`, independent of `a`), row sum
`q Σ_j h(X_i - X_j)` changes by `≤ C N² (|ΔX_i| + q Σ_j |ΔX_j|)`, max over `i`; positions along the live lift
are `C¹` (`lifetime_facts`), wrapping is irrelevant since `hKernel` is periodic in the torus. -/
theorem R_lipschitz_flow (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (Z : Config g N) (t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ → survives g s t₂ Z →
        |Rval g a (configPos (liveFlow g s t₂ Z)) - Rval g a (configPos (liveFlow g s t₁ Z))| ≤
          C * (N:ℝ)^2 * ∫ u in Icc t₁ t₂, ∑ i, ‖(liveFlow g s u Z i).2‖ := by
  sorry

/-- A11b (TeX L703-709): exit through `R ≥ 100` costs `≤ C(1+T) e^{C M e^{AT}}/N`: reaching `100` from `≤ 50`
(on `R > 50`) requires variation `≥ 50`; `E_{M,t}` of the variation is bounded via the speed bound
`velocity_integration` (componentwise `|V_i|`), `l2_bound` and `RowEstimate (2)`:
`C_T e^{C_T M} q⁻² N Q(R>50)^{1/2} ≤ C_T e^{C_T M} N³ N^{-15} = C_T e^{C_T M} N^{-12}`.
Proof route also uses `R_lipschitz_flow` and the initial restriction `R(0) ≤ 50`. -/
theorem R_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N
            (fun _ Y => 100 ≤ Rval g a (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  sorry

/-- A3a, initial failure (TeX L524-526): `P(¬InitGood) ≤ C e^{-cM} + C/N`, `c` independent of `T`.
Proof route: `split_decomposition` (`|B - L - D - J| ≤ C`, `J(0) = 0` once all distances exceed `q`),
`RowEstimate (3)` for `L` (Chernoff), `RowEstimate (1)` with `k = 0` and the restriction `R ≤ 100`
(Chernoff for `D`) together with `RowEstimate (2)` (`R ≤ 50` fails with probability `≤ C N^{-30}`);
`P(min r_ij ≤ 4q) ≤ C N² q³ = C/N` by radial integration.  Only the product law is used
(`markedLaw_facts`), so `ρ` is any density `≤ Cρ`. -/
theorem initial_failure (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N {Z | ¬ InitGood g a ρ M Z} ≤
          ENNReal.ofReal (C * Real.exp (-c * M) + C / N) := by
  sorry

/-- The loss estimate with explicit time dependence (TeX L752-753): `P(τ_M ≤ T) ≤ C e^{-cM} +
C(1+T) e^{C M e^{AT}}/N` for all `T ≥ 0`, with `c, C, N₀` independent of `T`, `M`, `ρ`. -/
def LongLossEstimate (g : Geometry) (s : Sign) (β Cρ a A : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
    Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      initialLaw g β ρ N {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ≤
        ENNReal.ofReal (C * Real.exp (-c * M) + timeWeight C M A T / N)

/-- The loss estimate `eq:loss` (TeX L524-535) in the paper's form: `c` independent of `T`,
`C_T, N₀` depend on `T`, not on `ρ`, `M`, `N`. -/
def LossEstimate (g : Geometry) (s : Sign) (β Cρ a A : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
    Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      initialLaw g β ρ N {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ≤
        ENNReal.ofReal (C * Real.exp (-c * M) + C * Real.exp (C * M) / N)

/-- A3b with explicit time (TeX L524-535 together with TeX L752-753): for `a` as in `RowEstimate`
there is `A₀` such that for every `A ≥ A₀` and either sign the explicit-time loss estimate holds.
Assembly (TeX L698-701, "adding the bounds, including the initial loss"): by `stopTime_facts` (1, 2, 5)
`{τ_M ≤ T} ⊆ {¬InitGood} ∪` exits through (i) (`L`-part `L_exit`, `R`-part `R_exit`), (ii)
(`twoPairs_exit`), (iii) (`lowEnergy_exit`), (iv) (`closeReach_exit`) (the stop is attained, `τ > 0`
after `InitGood`; failure of the flow before `T` forces (iv));  finite union (subadditivity);
`N⁴q⁵ = N²q³ = 1/N`; constants enlarged so that one `C` and one `N₀` serve all terms. -/
theorem loss_explicit (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → LongLossEstimate g s β Cρ a A := by
  sorry

/-- A3c, `eq:loss` in the paper's form is the explicit-time form with `C_T := C(1+T) + C e^{AT}`:
`(1+T) e^{C M e^{AT}} ≤ e^{C_T M}`.  Purely arithmetic. -/
theorem loss_of_explicit (g : Geometry) (s : Sign) (β Cρ a A : ℝ)
    (h : LongLossEstimate g s β Cρ a A) : LossEstimate g s β Cρ a A := by
  obtain ⟨c, C, hc, hC, N₀, hb⟩ := h
  refine ⟨c, hc, fun T hT => ?_⟩
  have hexp : 0 < Real.exp (A * T) := Real.exp_pos _
  refine ⟨C * (1 + T) + C * Real.exp (A * T), by positivity, N₀, fun ρ hρ N hN hN2 M hM => ?_⟩
  refine (hb T hT.le ρ hρ N hN hN2 M hM).trans (ENNReal.ofReal_le_ofReal ?_)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : C ≤ C * (1 + T) + C * Real.exp (A * T) := by nlinarith [mul_pos hC hexp, mul_nonneg hC.le hT.le]
  have h2 : C * (1 + T) ≤ C * (1 + T) + C * Real.exp (A * T) := by nlinarith [mul_pos hC hexp]
  have h3 : Real.exp (C * M * Real.exp (A * T)) ≤
      Real.exp ((C * (1 + T) + C * Real.exp (A * T)) * M) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hC.le hT.le, mul_pos hC hexp]
  have h4 : timeWeight C M A T ≤ (C * (1 + T) + C * Real.exp (A * T)) *
      Real.exp ((C * (1 + T) + C * Real.exp (A * T)) * M) := by
    unfold timeWeight
    calc C * (1 + T) * Real.exp (C * M * Real.exp (A * T))
        ≤ (C * (1 + T) + C * Real.exp (A * T)) * Real.exp (C * M * Real.exp (A * T)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : C * Real.exp (-c * M) ≤ (C * (1 + T) + C * Real.exp (A * T)) * Real.exp (-c * M) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h6 := div_le_div_of_nonneg_right h4 hN0.le
  linarith

end ThermalChaos
