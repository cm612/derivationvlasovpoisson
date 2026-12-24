import Mathlib
import ThermalChaos.Paths.Motion
import ThermalChaos.Infra.Flow

/-! # Gate E2b, Part E main part: proof plan of the Paths block (blueprint, NOT part of the library).

Plain file, namespace `ThermalChaos.PathsProofs`.  Split lemmas of `Paths/*` with `sorry` (docstring = route, size,
`[R]`), and PROVED assemblies:
* `gronwall_comparison_of_plan`  from `gw_phase_bound`, `gw_second_term`
* `force_mean_lower_of_plan`  from `fl_cones`, `fl_exchange`
* `no_close_encounters_of_plan`  from the frozen `min_distance_probability`, `tagged_probability`, `row_estimate`,
  `loss_explicit`, `loss_of_explicit`
Findings (E-PROOFS-MAIN §0.4): no false statement; the docstring of `empirical_paths` hides a lift-versus-periodic gap
(`ep_lift_periodic`), that of `tagged_transfer` has a wrong factor `N^{1/12}` on the mean part (the statement is true:
subtract the mean on the true law). -/

namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-! ## FO. force error (T1, T2) -/

/-- `∇U = ∫ ∇G(x - y) dμ(y)`: differentiation under the integral sign with the dominating function
`C r^{-2}` (locally integrable in `ℝ³`), `hasFDerivAt_integral_of_dominated_of_fderiv_le` after cutting the
singularity (`potential_bounds`, `green_bounds`); torus: periodic `∇G`.  50 lines [R]. -/
theorem gradPotential_eq (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (x : Pos) :
    HasGradientAt (potential g ρ) (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) x := by
  sorry

/-- `E` is periodic on the torus (`E = σ ∇U`, `W = 0`; `U(x) = ∫ G(x - y) dμ(y)` is periodic because `G` is,
`TorusGreenSpec.periodic`; the gradient of a periodic function is periodic: translate the `HasGradientAt`), and
`E` is globally Lipschitz with the constant `B` of `equilibrium_regular` (`Convex.norm_image_sub_le_of_norm_fderiv_le`
on the convex set `univ`).  Used by `gw_*`, `force_double_integration`, `moving_path_invariance` to pass between
lifts and cell representatives.  30 lines. -/
theorem E_periodic_lipschitz (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      (∀ x y : Pos, ‖E g s ρ x - E g s ρ y‖ ≤ B * ‖x - y‖) ∧
      (g = .torus → ∀ x k : Pos, k ∈ lattice → E g s ρ (x + k) = E g s ρ x) := by
  sorry

/-- Exchangeability of the rows: `E_Q ‖row_i‖` does not depend on `i` (`pi_map_perm` of Part A applied to the swap
`i ↔ i₀`, which fixes `Measure.pi` of identical factors); so `E_Q Y_q = E_Q ‖row_{i₀}‖` because `N q = 1`
(`lintegral_finset_sum`, `ENNReal.ofReal_sum_of_nonneg`, measurability from `yforce_bounded_measurable`).  35 lines. -/
theorem fl_exchange (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (i₀ : Fin N) :
    ∫⁻ X, ENNReal.ofReal (Yforce g ρ (q N) X) ∂(Measure.pi fun _ : Fin N => mu g ρ) =
      ∫⁻ X, ENNReal.ofReal (‖q N • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i₀),
          (if q N ≤ distance g (X i₀).val (X j).val
            then gradient (green g) ((X i₀).val - (X j).val) else 0) -
          gradient (potential g ρ) (X i₀).val‖) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  sorry

/-- Efron-Stein for a bounded measurable function of iid coordinates (no cited theorem assumed in the paper):
`Var f ≤ ½ Σ_i E (f(X) - f(X^{(i)}))²` with `X^{(i)}` the array with coordinate `i` resampled.  Route: Doob
martingale `E[f | X_1..X_k]` (`Measure.pi` over `Fin k` splitting, `lintegral_prod`), orthogonality of martingale
differences, conditional Jensen.  80 lines [R: bookkeeping of the filtration on `Fin N → α`].  Shared with nothing else
but used for `force_variance`. -/
theorem efron_stein {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (f : (Fin N → α) → ℝ) (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    evariance f (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal ((1/2) * ∑ i : Fin N, ∫ x, ∫ y, (f x - f (Function.update x i y))^2 ∂μ
        ∂(Measure.pi fun _ : Fin N => μ)) := by
  sorry

/-- Near part of the row force (`q ≤ r < ℓ`, `ℓ = N^{-1/3}`): `E q Σ_i ‖q Σ_{j≠i, q ≤ r_ij < ℓ} ∇G(X_i - X_j)‖ ≤ C ℓ`:
`‖∇G‖ ≤ C r^{-2}` (`rf_gradient_green` of the Stop plan), `ball_integral` with `p = 2`, `N q = 1`.  30 lines. -/
theorem fe_near (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ X, ENNReal.ofReal (q N * ∑ i : Fin N, q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (if q N ≤ distance g (X i).val (X j).val ∧ distance g (X i).val (X j).val < (N:ℝ)^(-(1/3 : ℝ))
            then ‖gradient (green g) ((X i).val - (X j).val)‖ else 0))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/3 : ℝ))) := by
  sorry

/-- Far part: with `U_ℓ(x) = ∫ 1_{r ≥ ℓ} ∇G(x - y) dμ(y)`, `E q Σ_i ‖q Σ_{j≠i} 1_{r_ij ≥ ℓ} ∇G(X_i - X_j) -
U_ℓ(X_i)‖ ≤ C ℓ`: conditionally on `X_i` the summands are iid with variance `≤ ∫_{r ≥ ℓ} |∇G|² ≤ C/ℓ`, so the
`L²` norm is `√(q² N · C/ℓ) = √(C q/ℓ) = C ℓ`; the shift `(N-1)q - 1 = -q` costs `q ‖U_ℓ‖ ≤ C q`.  45 lines. -/
theorem fe_far (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ X, ENNReal.ofReal (q N * ∑ i : Fin N, ‖q N • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (if (N:ℝ)^(-(1/3 : ℝ)) ≤ distance g (X i).val (X j).val
            then gradient (green g) ((X i).val - (X j).val) else 0) -
          ∫ y, (if (N:ℝ)^(-(1/3 : ℝ)) ≤ distance g (X i).val y.val
            then gradient (green g) ((X i).val - y.val) else 0) ∂mu g ρ‖)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (N:ℝ)^(-(1/3 : ℝ))) := by
  sorry

/-- `E_Q A_i² ≤ C` for `A_i = q Σ_{j≠i} r_ij^{-2} 1_{r_ij ≥ q}`: mean `≤ C` (`∫_q r^{-2} r² dr ≤ C`), variance
`q² N E r^{-4} 1_{r ≥ q} = q ∫_q^1 r^{-2} dr ≤ 1` (independence given `X_i`, `ball_integral` complement).  35 lines. -/
theorem force_A_moment (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      ∫⁻ X, ENNReal.ofReal ((Aforce g X i)^2) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C := by
  sorry

/-- Boundedness and measurability of `Yforce` for fixed `N` (needed to apply `efron_stein`): `|∇G| ≤ C q^{-2}` on
`r ≥ q`, `‖∇U‖ ≤ C` (`potential_bounds`), `gradient (green g)` Borel off the singular set.  25 lines. -/
theorem yforce_bounded_measurable (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    Measurable (fun X : Fin N → Position g => Yforce g ρ (q N) X) ∧
      ∃ B : ℝ, ∀ X : Fin N → Position g, |Yforce g ρ (q N) X| ≤ B := by
  sorry

/-! ## CP. comparison of trajectories (T3, T4) -/

/-- Phase-space part of the Gronwall comparison: `sup_t phaseDistance(live_i(t), ref_i(t)) ≤ C F_i` with
`F_i = forcingError`.  Lifts `δ = X - X̄`, `η = V - V̄`, `δ' = η`, `η' = (a_i - E(X_i)) + (E(X_i) - E(X̄_i))`, so
`|δ| + |η|` obeys `u' ≤ |a_i - E(X_i)| + (1 + Lip) u`; Gronwall (`norm_le_gronwallBound_of_norm_deriv_right_le`);
periodic distance `≤` lift distance (`geometry_facts` 8, 12).  The reference lift is the global solution
`referenceLift`; `E` globally Lipschitz and periodic (`equilibrium_regular`, constants uniform in `ρ`).
70 lines [R]. -/
theorem gw_phase_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z → ∀ i : Fin N,
        sSup {r | ∃ t ∈ Icc 0 T, r = phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))} ≤
          C * forcingError g s ρ T Z i := by
  sorry

/-- Second term of `pathError`: `∫ ‖a_i - E(X̄_i)‖ ≤ ∫ ‖a_i - E(X_i)‖ + Lip ∫ |X - X̄| ≤ (1 + Lip T C) F_i`
(`gw_phase_bound`, periodicity of `E`).  25 lines. -/
theorem gw_second_term (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z → ∀ i : Fin N,
        ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
          E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖ ≤ C * forcingError g s ρ T Z i := by
  sorry

/-- `gronwall_comparison` PROVED from the two per-particle bounds. -/
theorem gronwall_comparison_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z →
        pathError g s ρ T Z ≤ C * (q N * ∑ i, forcingError g s ρ T Z i) := by
  obtain ⟨C₁, hC₁, h1⟩ := gw_phase_bound g hg s β Cρ T hβ hCρ hT
  obtain ⟨C₂, hC₂, h2⟩ := gw_second_term g hg s β Cρ T hβ hCρ hT
  refine ⟨C₁ + C₂, by positivity, fun ρ heq N hN Z hZ => ?_⟩
  unfold pathError
  have hq : 0 ≤ q N := by unfold q; positivity
  have : ∀ i : Fin N, sSup {r | ∃ t ∈ Icc 0 T, r =
        phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))} +
      ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖ ≤ (C₁ + C₂) * forcingError g s ρ T Z i := by
    intro i
    have := h1 ρ heq N hN Z hZ i
    have := h2 ρ heq N hN Z hZ i
    linarith
  calc q N * ∑ i, _ ≤ q N * ∑ i, (C₁ + C₂) * forcingError g s ρ T Z i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => this i) hq
    _ = (C₁ + C₂) * (q N * ∑ i, forcingError g s ρ T Z i) := by
        rw [← Finset.mul_sum]; ring

/-- Pointwise identity `a_i - E(X_i) = σ (q Σ_{j≠i} ∇G(X_i - X_j) - ∇U(X_i))` (the `∇W` terms cancel;
`E = -∇W + σ ∇U`, `gradPotential_eq`; periodic `∇G`, `∇U` so cell representatives are admissible) and continuity of
`t ↦ ‖a_i - E(X_i)‖` on `[0,T]` (alive path, distinct positions) so that `∫ Σ = Σ ∫` is genuine.  Then
`forcing_eq_Y0`.  45 lines. -/
theorem fy_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (hN : 2 ≤ N) (Z : Config g N) (t : ℝ)
    (hs : survives g s t Z) :
    q N * ∑ i, ‖particleAcceleration g s (liveLift g s t Z) i - E g s ρ (liveLift g s t Z i).1‖ =
      Yforce g ρ 0 (configPos (liveFlow g s t Z)) := by
  sorry

/-- Position-only part of `force_error_transfer`: `E_{M,t}|Y_q(X) - E_Q Y_q| ≤ C e^{β(M+K)} N^{-1/2}`:
`velocity_integration` (1) (Stop), Cauchy-Schwarz with `l2_bound` (`‖P S^{1/2}‖₂ ≤ ‖P S‖₂`, `S ≥ 1`) and
`force_variance`.  35 lines. -/
theorem fet_fluct (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal
          |Yforce g ρ (q N) (configPos Z) - ∫ X, Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N => mu g ρ)|) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/2 : ℝ))) := by
  sorry

/-- Singular part: `0 ≤ Y_q - Y_0 ≤`-type difference `|Y_0 - Y_q| ≤ q Σ_i q Σ_{j: r_ij < q} C r_ij^{-2} = C q² Σ_{i≠j}
1_{r<q} r^{-2}`, then `velocity_integration` (1) with `S^{1/2}` and `marked_pair` (`p = 1/2`, two marks): each pair
`C q² ∫_{r<q} r^{-2} (q/r)^{1/2} dx = C q²·q^{1/2}·q^{1/2}... = C q³·q^{-1}`; total `N² · C q³ = C q`.  45 lines. -/
theorem fet_near (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal
          |Yforce g ρ 0 (configPos Z) - Yforce g ρ (q N) (configPos Z)|) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * q N) := by
  sorry

/-! ## EN. encounters (T6, T7) -/

/-- Deterministic cover for `min_distance_probability`: `closeBad(T, b) ⊆ {τ_M ≤ T} ∪ closeEncounter(b)`
(`stopTime_facts` 1: `τ ≤ ζ`, so failure before `T` gives `τ ≤ T`; if `τ_M > T` the path is alive on `[0,T]`, `τ > 0`,
so a pair within `b` at `t ≤ T < τ` is a `closeEncounter`).  20 lines. -/
theorem md_cover (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 0 < a)
    (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (A T M b : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hM : 0 < M) :
    {Z : Config g N | closeBad g s T b Z} ⊆
      {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ∪ closeEncounter g s a ρ M A T N b := by
  sorry

/-- Real analysis of `T6`: given `LossEstimate`-constants `(c, C₀, N₀)` and the crossing constant `C₁`, with
`x = δ + 1/N ∈ (0, 2]` and `M = 1 + κ' log⁺(1/x)`: `C₀ e^{-cM} + C₀ e^{C₀ M}/N + C₁ e^{C₁ M}(δ² + δ) ≤ C x^α`,
`α = min(κ'c, 1 - κ'(C₀+C₁))`.  Small `N < N₀` by enlarging `C`.  50 lines. -/
theorem md_arith (c C₀ C₁ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ, 0 < x → x ≤ 2 → ∃ M : ℝ, 1 ≤ M ∧
      C₀ * Real.exp (-c * M) + (C₀ + C₁) * Real.exp ((C₀ + C₁) * M) * x ≤ C * x ^ α := by
  sorry

/-- Second moment of the encounter counts (T7a): disjoint pairs independent (covariance `0`: `lintegral_prod`/
`IndepFun` of coordinates of the product law); same unordered pair `N² b³`, one common endpoint `N³ b⁶` after
conditioning on the common endpoint (including `E|w|² = 6/β`); divide by `(N b)²`.  Mean: `N² b³ E|w| / (N b)`.
Cut: `em_mean` 40, `em_cov_zero` 25, `em_var_same` 40, `em_var_shared` 60, assembly 40.  205 lines in all. -/
theorem em_cov_zero (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (hd : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) (b : ℝ) :
    covariance (fun Z : Config g N => if pairDist g (configPos Z) i j ≤ 2 * b then ‖(Z i).2 - (Z j).2‖ else 0)
      (fun Z : Config g N => if pairDist g (configPos Z) k l ≤ 2 * b then ‖(Z k).2 - (Z l).2‖ else 0)
      (initialLaw g β ρ N) = 0 := by
  sorry

/-- Pointwise `E_Q[P S 1_{J>0} Y'] ≤ C (b + b²)` and the `J = 0` part (Cauchy-Schwarz with `encounter_moments`) of `T7b`;
the mean is subtracted on the TRUE law: `E[1_𝒢 Y(Z(t))] ≤ E_Q Y + E[1_𝒢 |Y(Z(t)) - E_Q Y|]`.  Cut: `tt_decomp` 40,
`tt_J0` 60 (`transfer_estimate`, `l2_bound`, `encounter_moments`), `tt_Jpos` 60 (`velocity_integration`
(2) componentwise, `marked_bound` `p = 1`).  [R] -/
theorem tt_decomp (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (A T M : ℝ)
    (t b : ℝ) :
    ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))
        ∂initialLaw g β ρ N ≤
      ENNReal.ofReal (∫ Z, encounterSpeed g b Z ∂initialLaw g β ρ N) +
      ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal
        |encounterSpeed g b (liveFlow g s t Z) - ∫ Z', encounterSpeed g b Z' ∂initialLaw g β ρ N|
        ∂initialLaw g β ρ N := by
  sorry

/-- Exchangeability: for symmetric `𝒢`, `E[1_𝒢 Σ_{j≠i} 1_{r_ij ≤ 2b}|w_ij|] = b · E[1_𝒢 Y]` (`SymmetricEvent`,
permutation invariance of `initialLaw`, `pi_map_perm` of Part A, `laws_symmetric`).  30 lines. -/
theorem tp_exchange (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (G : Set (Config g N)) (hG : MeasurableSet G) (hs : SymmetricEvent g G) (i : Fin N) (t b : ℝ)
    (ht : ∀ Z ∈ G, survives g s t Z) :
    ∫⁻ Z in G, ENNReal.ofReal (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        if pairDist g (configPos (liveFlow g s t Z)) i j ≤ 2 * b then
          ‖(liveFlow g s t Z i).2 - (liveFlow g s t Z j).2‖ else 0) ∂initialLaw g β ρ N =
      ENNReal.ofReal b * ∫⁻ Z in G, ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))
        ∂initialLaw g β ρ N := by
  sorry

/-- Deterministic tagged crossing: alive on `[0,T]`, initial distances `> 2b`, a pair `(i,j)` reaches `b`
⇒ `b ≤ ∫_0^T Σ_{j≠i} 1_{r_ij ≤ 2b} |w_ij| dt` (as `crossing_det` of the Stop plan, one tagged index).  40 lines. -/
theorem tp_crossing (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N) (Z : Config g N)
    (i : Fin N) (T b : ℝ) (hb : 0 < b) (hs : survives g s T Z)
    (h0 : ∀ j : Fin N, j ≠ i → 2 * b < pairDist g (configPos Z) i j)
    (hbad : taggedBad g s i T b Z) :
    ENNReal.ofReal b ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        if pairDist g (configPos (liveFlow g s t Z)) i j ≤ 2 * b then
          ‖(liveFlow g s t Z i).2 - (liveFlow g s t Z j).2‖ else 0) := by
  sorry

/-! ## EM. empirical measure of paths (T8) -/

/-- Lift versus periodic distance (the gap hidden in the docstring of `empirical_paths`): for two continuous lifts
with the same initial point on `[0,T]`, either the periodic sup distance stays `< 1/2` and then the lifted
distance equals it, or it is `≥ 1/2` and then `|Φ γ - Φ γ'| ≤ 2 ≤ 4 d`; hence
`|Φ γ - Φ γ'| ≤ max(L, 4) · (periodic sup of phase distances)` for every `PathBL T L Φ`.  Used with `pathError`'s
first term.  50 lines [R: the nearest-representative argument]. -/
theorem ep_lift_periodic (g : Geometry) (T L : ℝ) (hT : 0 < T) (Φ : (ℝ → LiftPhase) → ℝ)
    (hΦ : PathBL T L Φ) (γ γ' : ℝ → LiftPhase) (h0 : γ 0 = γ' 0) (hc : ContinuousOn γ (Icc 0 T))
    (hc' : ContinuousOn γ' (Icc 0 T)) :
    |Φ γ - Φ γ'| ≤ max L 4 * sSup {r | ∃ t ∈ Icc 0 T, r = phaseDistance g (project g (γ t)) (project g (γ' t))} := by
  sorry

/-- Chebyshev for iid paths: `Φ(refPath(Z_i))` are iid with mean `∫ Φ(refPath) dphaseLaw`, values in `[-1,1]`:
`P(|q Σ_i Φ(ref_i) - mean| > ε/2) ≤ 4/(ε² N)`.  Route: `ProbabilityTheory.meas_ge_le_variance_div_sq`,
`IndepFun.variance_sum`, `Measure.pi` coordinate independence (`iIndepFun_pi`).  35 lines. -/
theorem ep_chebyshev (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ) (Φ : (ℝ → LiftPhase) → ℝ)
    (hΦ : ∀ γ, |Φ γ| ≤ 1) (hm : AEStronglyMeasurable (fun z : Phase g => Φ (refPath g s ρ z)) (phaseLaw g β ρ))
    (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) [IsProbabilityMeasure (phaseLaw g β ρ)] :
    initialLaw g β ρ N {Z | ε / 2 < |(q N * ∑ i, Φ (refPath g s ρ (Z i))) -
        ∫ z, Φ (refPath g s ρ z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal (4 / (ε^2 * N)) := by
  sorry

/-! ## SH. sharpness (T5) -/

/-- Annulus event of `force_mean_lower`: with probability `≥ c₀` exactly one other index lies in
`ℓ ≤ r_{ij} ≤ 2ℓ` (binomial, annulus mass `≍ N^{-1}`, `ρ ≥ c` on a ball: `equilibrium_regular`), the remaining indices
outside the annulus.  60 lines [R]. -/
theorem fl_annulus (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → ∀ i₀ : Fin N,
      ENNReal.ofReal c₀ ≤ (Measure.pi fun _ : Fin N => mu g ρ)
        {X | ∃! j : Fin N, j ≠ i₀ ∧ (N:ℝ)^(-(1/3 : ℝ)) ≤ distance g (X i₀).val (X j).val ∧
          distance g (X i₀).val (X j).val ≤ 2 * (N:ℝ)^(-(1/3 : ℝ))} := by
  sorry

/-- Cone separation: conditionally on the annulus index `j` and all other marks, `X_j` is `ρ`-distributed on the
annulus; two opposite cones each carry conditional mass `≥ c`; the force contributions `q ∇G` of the two cones differ
by `≥ c q/ℓ² = c ℓ` (Coulomb singularity; torus correction `O(q)`), so `‖residual + force‖ ≥ cℓ/2` for one of them
(triangle inequality).  Yields `E ‖row force‖ ≥ c ℓ` for `X_0` in a fixed ball.  60 lines [R]. -/
theorem fl_cones (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → ∀ i₀ : Fin N,
      ENNReal.ofReal (c * (N:ℝ)^(-(1/3 : ℝ))) ≤
        ∫⁻ X, ENNReal.ofReal (‖q N • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i₀),
          (if q N ≤ distance g (X i₀).val (X j).val
            then gradient (green g) ((X i₀).val - (X j).val) else 0) -
          gradient (potential g ρ) (X i₀).val‖) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  sorry

/-- `force_mean_lower` PROVED from `fl_cones` and `fl_exchange` (`fl_annulus` is used inside `fl_cones`). -/
theorem force_mean_lower_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ENNReal.ofReal (c * (N:ℝ)^(-(1/3 : ℝ))) ≤
          ∫⁻ X, ENNReal.ofReal (Yforce g ρ (q N) X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  obtain ⟨c, hc, N₀, h⟩ := fl_cones g hg s β Cρ hβ hCρ
  refine ⟨c, hc, max N₀ 2, fun ρ heq N hN hN2 => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : 2 ≤ N := le_trans (le_max_right _ _) hN
  rw [fl_exchange g hg Cρ hCρ ρ heq.1 N hN2' ⟨0, by omega⟩]
  exact h ρ heq N hN0 ⟨0, by omega⟩

/-! ## TR. no close encounters from the three clauses -/

theorem no_close_encounters_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ η : ℝ, 0 < δ₀ ∧ 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤
          ENNReal.ofReal ε) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b → b ≤ η * (N:ℝ)^(-(1/2 : ℝ)) →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ ENNReal.ofReal ε) := by
  obtain ⟨a₀, ha₀, ha₀', hrow⟩ := row_estimate g hg β Cρ hβ hCρ
  have hrow' := hrow a₀ ha₀ le_rfl
  obtain ⟨A₀, hA₀, hA⟩ := loss_explicit g hg s β Cρ a₀ hβ hCρ hrow'
  have hloss := loss_of_explicit g s β Cρ a₀ A₀ (hA A₀ le_rfl)
  obtain ⟨C₁, α₁, hC₁, hα₁, h1⟩ := min_distance_probability g hg s β Cρ a₀ hβ hCρ hrow' A₀ hA₀ hloss T hT
  obtain ⟨C₂, α₂, hC₂, hα₂, h2⟩ := tagged_probability g hg s β Cρ a₀ hβ hCρ hrow' A₀ hA₀ hloss T hT
  -- close pairs
  set ε₁ : ℝ := (ε / C₁) ^ (1 / α₁) with hε₁
  have hε₁0 : 0 < ε₁ := Real.rpow_pos_of_pos (by positivity) _
  have hε₁α : ε₁ ^ α₁ = ε / C₁ := by
    rw [hε₁, ← Real.rpow_mul (by positivity)]
    rw [one_div, inv_mul_cancel₀ hα₁.ne', Real.rpow_one]
  -- tagged
  set η : ℝ := Real.sqrt (ε / (2 * C₂)) with hη
  have hη0 : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hη2 : η ^ 2 = ε / (2 * C₂) := Real.sq_sqrt (by positivity)
  set Nt : ℝ := (2 * C₂ / ε) ^ (1 / α₂) with hNt
  refine ⟨min 1 (ε₁ / 2), η, lt_min one_pos (by positivity), hη0,
    max ⌈2 / ε₁⌉₊ ⌈Nt⌉₊, fun ρ heq N hN hN2 => ⟨fun δ hδ hδ₀ => ?_, fun i b hb hbη => ?_⟩⟩
  · have hN1 : 2 / ε₁ ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hN)
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hinv : (N:ℝ)⁻¹ ≤ ε₁ / 2 := by
      rw [inv_le_comm₀ hNpos (by positivity)]
      calc (ε₁ / 2)⁻¹ = 2 / ε₁ := by field_simp
        _ ≤ N := hN1
    have hδ1 : δ ≤ 1 := le_trans hδ₀ (min_le_left _ _)
    have hδ2 : δ ≤ ε₁ / 2 := le_trans hδ₀ (min_le_right _ _)
    refine (h1 ρ heq N hN2 δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (δ + (N:ℝ)⁻¹) ^ α₁ ≤ ε₁ ^ α₁ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hα₁.le
    rw [hε₁α] at this
    calc C₁ * (δ + (N:ℝ)⁻¹) ^ α₁ ≤ C₁ * (ε / C₁) := by gcongr
      _ = ε := by field_simp
  · have hNt' : Nt ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine (h2 ρ heq N hN2 i b hb).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb2 : (N:ℝ) * b ^ 2 ≤ η ^ 2 := by
      have h0 : 0 ≤ b := hb.le
      have hsq : b ^ 2 ≤ η ^ 2 * ((N:ℝ)^(-(1/2 : ℝ))) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ h0 hbη 2
      have hN12 : ((N:ℝ)^(-(1/2 : ℝ))) ^ 2 = (N:ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
        rw [Real.rpow_neg_one]
      rw [hN12] at hsq
      calc (N:ℝ) * b ^ 2 ≤ (N:ℝ) * (η ^ 2 * (N:ℝ)⁻¹) := by gcongr
        _ = η ^ 2 := by field_simp
    have hNa : 2 * C₂ / ε ≤ (N:ℝ) ^ α₂ := by
      calc 2 * C₂ / ε = Nt ^ α₂ := by
            rw [hNt, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hα₂.ne', Real.rpow_one]
        _ ≤ (N:ℝ) ^ α₂ := Real.rpow_le_rpow (by positivity) hNt' hα₂.le
    have hNb : (N:ℝ) ^ (-α₂) ≤ ε / (2 * C₂) := by
      rw [Real.rpow_neg hNpos.le]
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos hNpos _) (by positivity)]
      calc (ε / (2 * C₂))⁻¹ = 2 * C₂ / ε := by field_simp
        _ ≤ _ := hNa
    calc C₂ * ((N:ℝ) * b ^ 2 + (N:ℝ) ^ (-α₂)) ≤ C₂ * (ε / (2 * C₂) + ε / (2 * C₂)) := by
          gcongr; rw [← hη2]; exact hb2
      _ = ε := by field_simp; ring

end ThermalChaos.PathsProofs
