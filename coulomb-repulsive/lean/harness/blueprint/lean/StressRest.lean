import RepulsiveChaos.Stress.Work
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Blueprint statements: the open statements of `Stress/Correction.lean`, `Stress/Setting.lean` (D2), `Stress/Work.lean`

Statements only (`sorry` proofs).  Proof sketches, sizes, truth checks and the order of coding are in
`harness/blueprint/STRESS-REST.md`.  Covered here: `excursion_budget_facts` (D2), `transition_correction_bound` (D6),
`stress_action_bound` (D3a), `growing_work_bound` (D14) and `removable_work_bound` (D15).  `stress_chord_bound` and
`pair_correction_bound` are in `StressChord.lean`.  Definitions copied verbatim from `StressChord.lean` (move them to the
library once): `Vu chiU Zu Hu accelSum ind11 thetaW wtI locSecond2 nDot perpW ciInner ciInnerDeriv ciDeriv transitionIntegrand remB remC remD remE accelVec`.

Quantifier convention: every `∃ C` precedes all trajectory data (`n d p a P H s rho c ...`).
-/

namespace RepulsiveChaos.StressRest

open MeasureTheory Set
open Classical
open scoped ENNReal

section Defs
variable {n d : ℕ}

/-- `V_u = (1-u) V_j + u V_i`. -/
noncomputable def Vu {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) (u : ℝ) : Pos :=
  chord u (scaledV a H τ i) (scaledV a H τ j)

/-- `χ_u = χ(V_u - b)`. -/
noncomputable def chiU {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  velocityWeight (Vu a H τ i j u - frameVec b)

/-- `Z_u = (1-u) Z_j + u Z_i`. -/
noncomputable def Zu (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : Space (d + 1) :=
  chord u (frameZ a P H τ b i) (frameZ a P H τ b j)

/-- `h_u = Z_u' = (1-u) h_j + u h_i`. -/
noncomputable def Hu (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : Space (d + 1) :=
  chord u (frameH a P H τ b i) (frameH a P H τ b j)

/-- `|V_i'| + |V_j'|`. -/
noncomputable def accelSum {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  ‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖

/-- Indicator of `‖W‖ ≤ 11` (the support of `ψ` and of its derivative). -/
noncomputable def ind11 {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  if ‖scaledW a H τ i j‖ ≤ 11 then 1 else 0

/-- `Θ_ij`. -/
noncomputable def thetaW (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) : ℝ :=
  ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)

/-- `D²A_b(v)[x, y]` (second derivative of the local field `A_b`; `locSecond P b v x = locSecond2 P b v x x`). -/
noncomputable def locSecond2 (P : CoordinateProj d) (b : Frame) (v x y : Pos) : Space (d + 1) :=
  fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w x) v y

/-- `n' = r⁻¹ (W - ⟨n, W⟩ n)`, the derivative of the unit vector `n_ij`. -/
noncomputable def nDot (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  (scaledR a H τ i j)⁻¹ • (scaledW a H τ i j -
    inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j)

/-- The transverse relative velocity `W^⊥ = W - ⟨n, W⟩ n`. -/
noncomputable def perpW (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  scaledW a H τ i j - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j

/-- `⟨D²A(V_u)[n,n], ∇φ(Z_u)⟩`; `correctionIntegrand = ψ(W) ∫_0^1 ciInner du` (rfl). -/
noncomputable def ciInner (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) (u : ℝ) : ℝ :=
  inner ℝ (locSecond P b (Vu a H τ i j u) (scaledN a H τ i j))
    (gradient φ (Zu a P H τ b i j u))

/-- The explicit `τ`-derivative of `ciInner` (chain rule: `V_u' = (1-u)V_j' + u V_i'`, `n'`, `Z_u' = h_u`). -/
noncomputable def ciInnerDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) (u : ℝ) : ℝ :=
  inner ℝ (fderiv ℝ (fun v : Pos => locSecond P b v (scaledN a H τ i j)) (Vu a H τ i j u)
      (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)))
      (gradient φ (Zu a P H τ b i j u)) +
    inner ℝ (locSecond2 P b (Vu a H τ i j u) (nDot a H τ i j) (scaledN a H τ i j) +
        locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (nDot a H τ i j))
      (gradient φ (Zu a P H τ b i j u)) +
    inner ℝ (locSecond P b (Vu a H τ i j u) (scaledN a H τ i j))
      (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u))

/-- Derivative of `τ ↦ correctionIntegrand`: `ψ'(W)[W'] ∫ ciInner + ψ(W) ∫ ciInnerDeriv`. -/
noncomputable def ciDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
      (∫ u in Icc (0 : ℝ) 1, ciInner a P H τ φ b i j u) +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, ciInnerDeriv p a P H τ φ b i j u

/-- Weights `χ_i (1 + ‖V_i - b‖)` and `Θ_ij = ∫_0^1 χ_u (1 + ‖V_u - b‖) du`. -/
noncomputable def wtI (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) : ℝ :=
  frameChi a H τ b i * (1 + ‖scaledV a H τ i - frameVec b‖)

/-- One summand of the integrand of `transitionIntegral`. -/
noncomputable def transitionIntegrand (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  (1 + 1 / (2 - p.sigma)) * ell p H *
    (deriv stressTheta (scaledR a H τ i j) * inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
      correctionIntegrand a P H τ c b i j)

/-- Remainder B: acceleration terms `ℓ μ 1_{‖W‖≤11} (|V_i'|+|V_j'|) Θ`. -/
noncomputable def remB (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  ell p H * stressMu (scaledR a H τ i j) * ind11 a H τ i j * accelSum p a H τ i j *
    thetaW a H b i j τ

/-- Remainder C: transverse velocity `F_H ‖W^⊥‖ 1_{‖W‖≤11} Θ`. -/
noncomputable def remC (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  scaledForce p a H τ i j * ‖perpW a H τ i j‖ * ind11 a H τ i j * thetaW a H b i j τ

/-- Remainder D: fast pairs `F_H ‖W‖ 1_{‖W‖≥10} (wt_i + wt_j)`. -/
noncomputable def remD (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  scaledForce p a H τ i j * ‖scaledW a H τ i j‖ * (if 10 ≤ ‖scaledW a H τ i j‖ then 1 else 0) *
    (wtI a H b i τ + wtI a H b j τ)

/-- Remainder E: external forces `wt_i ‖f_i‖ / H²`. -/
noncomputable def remE (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) : ℝ :=
  wtI a H b i τ * ‖a.f (τ / H) i‖ / H ^ 2

/-- `(0, P A)` for an acceleration `A` (the derivative of `h`). -/
noncomputable def accelVec (P : CoordinateProj d) (A : Pos) : Space (d + 1) :=
  spaceTimeVector 0 (projection P A)

end Defs

/-! ## Part A. `excursion_budget_facts` (D2) -/

section PartA
variable {n d : ℕ}

/-- (A1) Tangent-affine `C¹` extension: a function with a continuous derivative on `[0,T]` (one-sided at the
endpoints) extends to a `C¹` function on `ℝ` with the same derivative bound
(`g t = f 0 + f' 0 * t` for `t < 0`, `g t = f T + f' T * (t - T)` for `t > T`; `contDiff_one_iff_deriv`,
`ContinuousOn.piecewise`-style gluing with `hasDerivWithinAt`). -/
theorem c1_extension {f f' : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) (hc : ContinuousOn f' (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, |f' t| ≤ M) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ t ∈ Icc 0 T, g t = f t) ∧
      (∀ t ∈ Icc 0 T, deriv g t = f' t) ∧ ∀ t, |deriv g t| ≤ M := by
  sorry

/-- (A2) The pair radius `τ ↦ scaledR a H τ i j` on `[0, H s]` is `C¹` with derivative `⟨n, W⟩`
(`pos_ode`, chain rule for `‖·‖` at a nonzero point, `τ/H` rescaling), `|⟨n,W⟩| ≤ 2 N^D / H`
(`polyBound`); `c1_extension` gives a global `C¹` extension with the same bound. -/
theorem scaledR_c1_extension (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ τ ∈ Icc 0 (H * s), g τ = scaledR a H τ i j) ∧
      (∀ τ ∈ Icc 0 (H * s), deriv g τ = inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) ∧
      ∀ τ, |deriv g τ| ≤ 2 * (p.N : ℝ) ^ p.D / H := by
  sorry

/-- (A3) `DeepExcursion` is stable under enlarging the horizon: if `e` is deep on `[0,T']` and `e.2 ≤ T ≤ T'`
then it is deep on `[0,T]`; conversely deep on `[0,T]` implies deep on `[0,T']`.  Hence
`retainedExcursion a H s rho i j e → retainedExcursion a H t rho i j e` for `s ≤ t`, and every excursion deep for
horizon `H t` with `e.2 ≤ H s` is retained for horizon `H s`. -/
theorem retained_horizon (a : StressPaths n) {H s t rho : ℝ} (hH : 0 < H) (hst : s ≤ t) (i j : Fin n)
    (e : ℝ × ℝ) :
    (retainedExcursion a H s rho i j e → retainedExcursion a H t rho i j e) ∧
    (retainedExcursion a H t rho i j e → e.2 ≤ H * s → retainedExcursion a H s rho i j e) := by
  sorry

/-- (A4) Measurability of the weight on the closed square: `(rho, e) ↦ ofReal (excursionDirection + excursionAffine)`
is measurable when restricted to `e ∈ Icc 0 (H s) ×ˢ Icc 0 (H s)` (continuity of `scaledN`, `frameChi`,
`excursionVector` in `e.1, e.2` on `[0,H s]`; `ContinuousOn.measurable_piecewise`); it is extended by `0` outside. -/
theorem excursion_weight_measurable (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    Measurable (fun e : ℝ × ℝ => if e ∈ Icc 0 (H * s) ×ˢ Icc 0 (H * s) then
      ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0) := by
  sorry

/-- (A5) The level budget is the finite sum of enumerated terms: for `rho ∈ [1/2,1]`, `levelBudget` is at most
`ofReal ell * ∑_{i<j} 4N^{2D} * ofReal C₀` (`retained_card_le`, `excursion_cost_le` of `FastProofs.lean`), hence `< ⊤`. -/
theorem levelBudget_lt_top (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (select : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho c select < ⊤ := by
  sorry

/-- (A6) Measurability in `rho`: for `i ≠ j` take `g` from `scaledR_c1_extension`, `(count, pairs)` from
`excursions_enumerable g` (`M = 2 N^D / H`); for `rho ∈ [1/2,1]` the `∑'` over `e` equals
`∑_{m < count rho} [retained ∧ select] ofReal(w (pairs m rho))`, a measurable function of `rho`
(`excursion_weight_measurable`, retained is a measurable condition on `(rho, e)` since it only involves `r e.1, r e.2`,
`‖W e.1‖, ‖W e.2‖` on the closed square), then `Finset.measurable_sum`/`Measurable.ennreal_tsum` and
`AEMeasurable.restrict`. RISK (plumbing, split in `levelBudget_enum` 90 and this one 130). -/
theorem levelBudget_enum (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    ∃ count : ℝ → ℕ, ∃ pairs : ℕ → ℝ → ℝ × ℝ, Measurable count ∧ (∀ m, Measurable (pairs m)) ∧
      ∀ rho ∈ Icc (1 / 2 : ℝ) 1,
        (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
            ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0) =
          ∑ m ∈ Finset.range (count rho), if retainedExcursion a H s rho i j (pairs m rho) then
            ENNReal.ofReal (excursionDirection a H i j (pairs m rho) +
              excursionAffine a P H c i j (pairs m rho)) else 0 := by
  sorry

theorem levelBudget_aemeasurable (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) :
    AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
      (volume.restrict (Icc (1 / 2 : ℝ) 1)) := by
  sorry

/-- (A7) Monotonicity in `s` (from `retained_horizon`, termwise in the `∑'`). -/
theorem levelBudget_mono (p : StressParams) (a : StressPaths n) {H s t rho : ℝ} (hH : 0 < H) (hst : s ≤ t)
    (P : CoordinateProj d) (c : FrameTests d) (select : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho c select ≤ levelBudget p a P H t rho c select := by
  sorry

/-- (A8) Increment, the single use of `deep_exits_increment`: for each pair take the extension `g` (`A2`) and the weight
`w rho e = ofReal(ell (dir + affine)) · 1_{retained-endpoint-speeds}` restricted to the closed square (`A4`,
bounded by `ofReal (ell C₀)`, `excursion_cost_le`).  The retained excursions at horizon `H t` are those at horizon `H s`
plus those with `H s < e.2` (`retained_horizon`).  `deep_exits_increment` gives the bound
`ofReal (ell C₀) * ∫⁻_{Ioc (H s) (H t)} ofReal |g'|` and `|g'| = |⟨n,W⟩| ≤ ‖W‖` so the integral is at most
`∫_{Ioc s t} ‖relV‖ du` (`integral_scale_div` change of variables `τ = H u`, `H ≥ 1`).  `ell ≤ lam`. -/
theorem levelBudget_increment :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s t : ℝ}, speedScale p H → 0 ≤ s → s ≤ t → t ≤ p.T →
      ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      (∫⁻ rho in Icc (1 / 2 : ℝ) 1, levelBudget p a P H t rho c (fun _ _ _ => True)) ≤
        (∫⁻ rho in Icc (1 / 2 : ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True)) +
          ENNReal.ofReal (C * p.lam * ∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  sorry

/-- (A9) `excursionBudget p a s < ⊤`: every member of the `sSup` set is `≤ ofReal (ell * ∑_{i<j} 4N^{2D} C₀ / 2)`
(`levelBudget_lt_top` quantitative form `levelBudget ≤ ofReal (ell * k^2 * 4 N^{2D} C₀)` and `volume (Icc (1/2) 1) = 1/2`). -/
theorem excursionBudget_lt_top :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ s ∈ Icc 0 p.T, excursionBudget p a s ≤ ENNReal.ofReal (C * p.lam * (p.k : ℝ) ^ 2 * (p.N : ℝ) ^ (2 * p.D)) := by
  sorry

/-- (A10) Monotone and increment for the `sSup` (`sSup_le`, `le_sSup`; `toReal` differences are legitimate by `A9`). -/
theorem excursionBudget_mono_increment :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤
          C * p.lam * (∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  sorry

/-- (A11) The three real budgets are integrals over `Icc 0 s` of nonnegative integrable functions
(`budgetW`, `budgetT`: bounded measurable on the compact interval by continuity of `x, v` and positivity of `relR`; `budgetB`
likewise; `StressData.distinct`, `continuous_x`, `continuous_v` and compactness give `inf relR > 0`), hence continuous in `s`,
nonnegative and monotone. -/
theorem budgets_continuous_nonneg (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    ContinuousOn (budgetW p a) (Icc 0 p.T) ∧ ContinuousOn (budgetT p a) (Icc 0 p.T) ∧
    ContinuousOn (budgetB p a) (Icc 0 p.T) ∧
    (∀ s ∈ Icc 0 p.T, 0 ≤ budgetW p a s ∧ 0 ≤ budgetT p a s ∧ 0 ≤ budgetB p a s ∧ 0 ≤ budgetE a s) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T → budgetE a s ≤ budgetE a t) := by
  sorry

/-- (A12) `budgetE a s ≤ p.extBound * p.k` for `s ∈ [0,T]` (monotone, `ext_sum`). -/
theorem budgetE_le (p : StressParams) (a : StressPaths n) (ha : StressData p a) {s : ℝ}
    (hs : s ∈ Icc 0 p.T) : budgetE a s ≤ p.extBound * p.k := by
  sorry

/-- (A13) `budgetZ` at `0` is `k` (`Icc 0 0` is null; `excursionBudget p a 0 = 0` since no deep excursion has `0 ≤ e.1 < e.2 ≤ 0`). -/
theorem budgetZ_zero (p : StressParams) (a : StressPaths n) : budgetZ p a 0 = p.k := by
  sorry

/-- (A14) Assembly of `excursion_budget_facts`.  Continuity of `budgetZ`: `A11`, and `excursionBudget.toReal` is continuous
(monotone with Lipschitz-type modulus `A10`, bounded by `A9`). -/
theorem excursion_budget_facts_assembly :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      (∀ s ∈ Icc 0 p.T, excursionBudget p a s < ⊤) ∧
      (∀ d : ℕ, d = 1 ∨ d = 2 → ∀ (P : CoordinateProj d) H s,
        speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
        AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
          (volume.restrict (Icc (1 / 2 : ℝ) 1)) ∧
        ∀ rho ∈ Icc (1 / 2 : ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True) < ⊤) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤
          C * p.lam * (∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)) ∧
      ContinuousOn (budgetZ p a) (Icc 0 p.T) ∧ budgetZ p a 0 = p.k := by
  sorry

end PartA

/-! ## Part B. `transition_correction_bound` (D6) -/

section PartB
variable {n d : ℕ}

/-- Frame-summed correction integrand `∑_b I_b`.  Unmatched crossings must be bounded for the *sum over frames*
(`∑_b sup_τ |I_b| ` is not bounded, `∑_b |I_b(τ)| ≤ C_I` at each fixed `τ` is). -/
noncomputable def ciSum (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d) (i j : Fin n) : ℝ :=
  ∑ b ∈ c.frames, correctionIntegrand a P H τ c b i j

/-- `I1 = ψ(W) ∫_u D²χ(V_u - b)[n₀,n₀] ⟨h_u, ∇φ(Z_u)⟩ du` with the direction `n₀` frozen
(first part of `correctionIntegrand`, `locA_facts`: `D²A[n,n] = D²χ[n,n] (1,P(v-b)) + 2 Dχ[n] (0,Pn)`). -/
noncomputable def i1Core (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (φ : Space (d + 1) → ℝ) (b : Frame)
    (i j : Fin n) (n₀ : Pos) : ℝ :=
  stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1,
    fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) n₀ n₀ *
      inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u))

/-- `I2 = 2 ψ(W) ∫_u Dχ(V_u - b)[n] ⟨(0,Pn), ∇φ(Z_u)⟩ du` (second part; `n` is the true direction). -/
noncomputable def i2Core (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (φ : Space (d + 1) → ℝ) (b : Frame)
    (i j : Fin n) : ℝ :=
  stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1,
    2 * (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
      inner ℝ (frameP a P H τ i j) (gradient φ (Zu a P H τ b i j u)))

/-- Explicit `τ`-derivative of `i1Core` (chain rule, `n₀` fixed): `ψ'[W'] ∫ … + ψ ∫ (D³χ[V_u'][n₀,n₀] ⟨h_u,∇φ⟩ +
D²χ[n₀,n₀] (⟨(0,P V_u'),∇φ⟩ + quad_φ(Z_u; h_u)))`. -/
noncomputable def i1CoreDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) (n₀ : Pos) : ℝ :=
  fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
      (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) n₀ n₀ *
        inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u))) +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1,
      (fderiv ℝ (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) w n₀ n₀) (Vu a H τ i j u - frameVec b)
          (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) *
        inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u)) +
       fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) n₀ n₀ *
        (inner ℝ (accelVec P (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)))
            (gradient φ (Zu a P H τ b i j u)) + chordK a P H τ b φ i j u))

/-- Majorant of `|i1CoreDeriv|` (uniform in unit `n₀`) and of the `I2`-weight variation:
`1_{‖W‖≤11} (|V_i'|+|V_j'|) Θ_ij + ψ ∫ χ_u K_u`; `ell * (…) 1_{r ≤ 1}` has integral `∫ remB + remA`. -/
noncomputable def frozenMajorant (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * chordK a P H τ b φ i j u

/-- (B0) The switch `θ = stressTheta`: smooth, `θ' ≥ 0`, `θ' = 0` outside `(1/2,1)`, `∫_{1/2}^1 θ' = 1`, `|θ'| ≤ Cθ`.
(`smoothSwitch_eq_smoothTransition`, `Real.smoothTransition`; `θ(1/2) = 0`, `θ(1) = 1`, `θ' ≥ 0` from monotonicity of
`smoothTransition`; FTC.) -/
theorem theta_facts :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ContDiff ℝ (⊤ : ℕ∞) stressTheta ∧ (∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) ∧
      (∀ r, r ∉ Ioo (1 / 2 : ℝ) 1 → deriv stressTheta r = 0) ∧
      ∫ r in Icc (1 / 2 : ℝ) 1, deriv stressTheta r = 1 := by
  sorry

/-- (B1) `∑_b |correctionIntegrand| ≤ C_I` for every pair, time and test (`‖∇φ‖ ≤ 1` by `ConvexLip`,
`locA_facts` for `D²A`, `‖n‖ = 1`, `frame_sum` for `∑_b χ_u (1+‖V_u-b‖)`, `velocityWeight_shift`). -/
theorem correctionIntegrand_sum_le :
    ∃ CI : ℝ, 0 < CI ∧ ∀ {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d),
      c.Valid → ∀ i j : Fin n, ‖scaledN a H τ i j‖ = 1 →
        ∑ b ∈ c.frames, |correctionIntegrand a P H τ c b i j| ≤ CI := by
  sorry

/-- (B2) Signed coarea (the only analytic input beyond `level_coarea`): for `r ∈ C¹(ℝ)`, `I` continuous on `[0,T]` and
`g` continuous with support in `[1/2,1]`,
`∫_{(0,T)} g(r) r' I = ∫ρ g(ρ) ∑_{regular crossings t at ρ} sign(r'(t)) I(t)`.
Proof: split `I = I⁺ - I⁻`, `sign = 1_{r'>0} - 1_{r'<0}`, four applications of `level_coarea` with the measurable weights
`w = ofReal (I^± 1_{±r'>0})` (`Measurable` since `I` is continuous on `Icc` and `deriv r` is measurable), convert `∫⁻` to `∫`
(integrability from `g` bounded and `∫⁻ w |r'| < ⊤`).  RISK (ENNReal/real conversions), split in two (positive part 100). -/
theorem signed_level_coarea {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r) {I g : ℝ → ℝ}
    (hI : ContinuousOn I (Icc 0 T)) (hg : Continuous g) (hsupp : ∀ ρ, ρ ∉ Icc (1 / 2 : ℝ) 1 → g ρ = 0) :
    (∫ t in Ioo 0 T, g (r t) * deriv r t * I t) =
      ∫ ρ, g ρ * ∑' t : ℝ, if regularCrossing r T ρ t then
        (if 0 < deriv r t then (1 : ℝ) else -1) * I t else 0 := by
  sorry

/-- (B3) Crossings telescope into complete excursions: at a regular level with `r 0 ≠ ρ ≠ r T`, the signed crossing sum
equals `∑_{complete excursions e} (I e.2 - I e.1)` up to at most two unmatched crossings, each of size `≤ M`
(`crossing_pairs`: for `e` complete, `r' (e.1) < 0 < r' (e.2)`, so the signs are `-1, +1`). -/
theorem crossing_sum_telescope {r : ℝ → ℝ} {T ρ M : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (hreg : ρ ∉ CriticalValues r T) (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) (I : ℝ → ℝ) (hM : ∀ t ∈ Icc 0 T, |I t| ≤ M) :
    ∃ passages : Finset (ℝ × ℝ), (∀ e, e ∈ passages ↔ CompleteExcursion r T ρ e) ∧
      |(∑' t : ℝ, if regularCrossing r T ρ t then (if 0 < deriv r t then (1 : ℝ) else -1) * I t else 0) -
        ∑ e ∈ passages, (I e.2 - I e.1)| ≤ 2 * M := by
  sorry

/-- (B4) Pair level formula (frame-summed): with `r = scaledR a H · i j` and `I = ciSum`,
`|∫_{Icc 0 (H s)} θ'(r) ⟨W,n⟩ I - ∫_{ρ ∈ [1/2,1]} θ'(ρ) ∑_{e complete}(I e.2 - I e.1)| ≤ 2 Cθ C_I`
(`signed_level_coarea` with `g = θ'`, `r` replaced by its `C¹` extension `scaledR_c1_extension`; `crossing_sum_telescope` with
`M = C_I`; the bad levels `r 0`, `r (H s)` and the critical values are null, `criticalValues_null`; `Icc` vs `Ioo` is null). -/
theorem pair_level_formula (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (i j : Fin n) (hij : i ≠ j) {CI Cθ : ℝ} (hCI : ∀ τ ∈ Icc 0 (H * s), |ciSum a P H τ c i j| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |(∫ τ in Icc 0 (H * s), deriv stressTheta (scaledR a H τ i j) * inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
        ciSum a P H τ c i j) -
      ∫ ρ in Icc (1 / 2 : ℝ) 1, deriv stressTheta ρ *
        ∑' e : ℝ × ℝ, if CompleteExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e then
          (ciSum a P H e.2 c i j - ciSum a P H e.1 c i j) else 0| ≤ 2 * Cθ * CI := by
  sorry

/-- (B5) FTC for the correction integrand: `τ ↦ correctionIntegrand a P H τ c b i j` is absolutely continuous on `[0, H s]`
with a.e. derivative `ciDeriv` (`vel_ode`: `v` is AC with a.e. derivative `dimAccel`; `x` is `C¹`; `ψ`, `locA`, `φ` smooth; the
only non-smooth ingredient is `n`, `C¹` off `r = 0`; differentiation under `∫_u` by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`),
and `ciDeriv` is integrable on `[0, H s]`.  Hence for `0 ≤ x ≤ y ≤ H s`: `I y - I x = ∫_{Icc x y} ciDeriv`.
RISK (AC of the composite, 130). -/
theorem correctionIntegrand_ftc (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid) (b : Frame)
    (hb : b ∈ c.frames) (i j : Fin n) (hij : i ≠ j) :
    IntegrableOn (fun τ => ciDeriv p a P H τ (c.test b) b i j) (Icc 0 (H * s)) ∧
      ∀ x y, 0 ≤ x → x ≤ y → y ≤ H * s →
        correctionIntegrand a P H y c b i j - correctionIntegrand a P H x c b i j =
          ∫ τ in Icc x y, ciDeriv p a P H τ (c.test b) b i j := by
  sorry

/-- (B6) Shallow excursions (complete, not deep, so `r ≥ ρ/2 ≥ 1/4` inside).  By `B5` and Fubini in `(ρ, τ)` (a time lies in at
most one excursion per level, interiors being disjoint, and an excursion at level `ρ ≤ 1` containing `τ` has `r τ ≤ 1`):
`|∫ρ θ'(ρ) ∑_{e shallow}(I e.2 - I e.1)| ≤ Cθ ∫_{Icc 0 (H s)} 1_{1/4 ≤ r ≤ 1} ∑_b |ciDeriv_b|`. -/
theorem shallow_part_le (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (i j : Fin n) (hij : i ≠ j) {Cθ : ℝ} (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |∫ ρ in Icc (1 / 2 : ℝ) 1, deriv stressTheta ρ *
        ∑' e : ℝ × ℝ, if CompleteExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e ∧
            ¬ DeepExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e then
          (ciSum a P H e.2 c i j - ciSum a P H e.1 c i j) else 0| ≤
      Cθ * ∫ τ in Icc 0 (H * s), (if 1 / 4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
        ∑ b ∈ c.frames, |ciDeriv p a P H τ (c.test b) b i j| else 0) := by
  sorry

/-- (B7) Shallow integral budget: `ell ∫_{1/4 ≤ r ≤ 1} ∑_b ∑_{i<j} |ciDeriv| ≤ C(λ k² + W + T + λB + U) + α A`.
Pointwise `|ciDeriv| ≲ remB + remC + remD + remE + (cross term)`, so `remB_budget`, `remCD_budget`, `remE_budget` of `StressChord.lean`
apply (`remE` gives `C k`, `ell ≤ λ`).  The cross term `⟨D²φ(Z_u) h_u, y⟩`, `y = D²A[n,n]`, is bounded by Cauchy-Schwarz for the positive
form `quad` (`hessian_symm`): `≤ α' S_H quad_P + C α'^{-1} ... quad_h` and `S_H ≍ ell` on `r ∈ [1/4,1]`,
`∑_{i<j} S_H ∫χ_u quad_P ≤ action` by `action_eq_and_pressure_le`; `quad_h` is the integrand of `U`. -/
theorem shell_derivative_budget (alpha : ℝ) (halpha : 0 < alpha) (sigma B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      ell p H * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 / 4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
            ∑ b ∈ c.frames, |ciDeriv p a P H τ (c.test b) b i j| else 0) ≤
        C * (p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s + p.lam * budgetB p a s +
          chordBudgetU p a P H s c) + alpha * (actionFamily p a P H s c).toReal := by
  sorry

/-- (B8) Deep excursions with a fast endpoint: `∑_{i<j} ∫ρ #{deep e : ‖W e.1‖ > 1 ∨ ‖W e.2‖ > 1} ≤ ∑_{i<j} ∫ 1_{1/2<r<1, ‖W‖>1} ‖W‖ dτ`
(`level_coarea` with `w = 1_{‖W‖ > 1}`; each such excursion has a regular fast crossing, `crossing_pairs`).  Times `ell`: for `‖W‖ > 1`,
`‖relV‖ > H ≥ 1`, so `min 1 ‖relV‖ = 1`; `dimForce ≥ c λ` on `[1/2,1]`; `ell ‖W‖ dτ = λ H^{-2} ‖relV‖ du`.  Cost `≲ budgetW`. -/
theorem fast_endpoint_excursions :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T →
      ENNReal.ofReal (ell p H) * (∫⁻ ρ in Icc (1 / 2 : ℝ) 1, ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if DeepExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e ∧
            (1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (C * budgetW p a s) := by
  sorry

/-- (B9a) Algebraic split `correctionIntegrand = I1 + I2` (`locA_facts` formula for `locSecond2`, linearity of `inner` and of
`∫_u`, `Hu = (1, P(V_u-b))`). -/
theorem correctionIntegrand_split (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d) (b : Frame)
    (i j : Fin n) (hc : c.Valid) (hb : b ∈ c.frames) :
    correctionIntegrand a P H τ c b i j =
      i1Core a P H τ (c.test b) b i j (scaledN a H τ i j) + i2Core a P H τ (c.test b) b i j := by
  sorry

/-- (B9b) `I1` on a retained excursion: change of direction costs `crossNorm`, then the frozen derivative.
`|I1(e.2; n⁺) - I1(e.1; n⁻)| ≤ |I1(e.2;n⁺) - I1(e.2;n⁻)| + ∫_e |i1CoreDeriv(·; n⁻)|`; the first term is the quadratic form
`D²χ[n⁺,n⁺] - D²χ[n⁻,n⁻]` of operator norm `≤ ‖D²χ‖ ‖n⁺⊗n⁺ - n⁻⊗n⁻‖ = ‖D²χ‖ crossNorm` (`rankOne_sine`), against `⟨h_u,∇φ⟩`
whose size is `≤ C (1+‖V_u-b‖)`, then `frame_sum` over `b`. -/
theorem retained_i1_variation :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s rho : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n), i ≠ j → ∀ e : ℝ × ℝ, retainedExcursion a H s rho i j e →
      ∑ b ∈ c.frames, |i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j) -
          i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)| ≤
        C₁ * excursionDirection a H i j e +
          ∑ b ∈ c.frames, ∫ τ in Icc e.1 e.2, |i1CoreDeriv p a P H τ (c.test b) b i j (scaledN a H e.1 i j)| := by
  sorry

/-- (B9c) `I2` on a retained excursion: `|I2(e.2) - I2(e.1)| ≤ C (excursionAffine e + ∑_b ∫_e 1_{‖W‖ ≤ 11} (|V_i'|+|V_j'|) Θ)`.
`I2 = 2ψ ∫ ⟨∇χ_u, excursionVector⟩`; `ψ ≠ 0 ⇒ ‖W‖ ≤ 11` so `‖∇χ_u‖ ≤ χ_u ≤ e^{11} χ_i`; put the endpoint with the smaller
`χ_i` on the variation of `excursionVector` (this is `excursionAffine`), and the variation of the coefficient `ψ ∇χ_u` costs
`∫_e (|ψ'||W'| + |D²χ| |V_u'|) ≲ ∫_e 1_{‖W‖≤11} accelSum Θ` (`|excursionVector| ≤ 1`). -/
theorem retained_i2_variation :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s rho : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n), i ≠ j → ∀ e : ℝ × ℝ, retainedExcursion a H s rho i j e →
      ∑ b ∈ c.frames, |i2Core a P H e.2 (c.test b) b i j - i2Core a P H e.1 (c.test b) b i j| ≤
        C₂ * (excursionAffine a P H c i j e +
          ∑ b ∈ c.frames, ∫ τ in Icc e.1 e.2, ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ) := by
  sorry

/-- (B9d) Uniform pointwise majorant: `|i1CoreDeriv ... n₀| ≤ C frozenMajorant` for every `n₀` with `‖n₀‖ = 1`
(`velocityWeight_facts`: `‖D^k χ‖ ≤ C χ`, `locA_facts`; `quad ≥ 0` so `D²χ[n₀,n₀] quad ≤ C χ quad`;
`‖h_u‖ ≤ 1 + ‖V_u - b‖`, `frame` weights absorbed in `thetaW`; `ψ' ≠ 0 ⇒ ‖W‖ ≤ 11`). -/
theorem i1CoreDeriv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
      (φ : Space (d + 1) → ℝ), AdmissibleTest φ → ∀ (b : Frame) (i j : Fin n) (n₀ : Pos), ‖n₀‖ = 1 →
      |i1CoreDeriv p a P H τ φ b i j n₀| ≤ C * frozenMajorant p a P H τ φ b i j := by
  sorry

/-- (B10) Level integration of the frozen majorant over retained deep excursions: for each pair, each time lies in at most one
excursion per level and levels range in an interval of length `1/2`; `retained_tsum_swap` (FastProofs P2.2) then
`ell ∫⁻ρ ∑'_e [retained] ∑_b ∫_e G ≤ ell ∫_{r ≤ 1} ∑_b G`, and `ell · frozenMajorant · 1_{r ≤ 1}` is `remB + remA` pointwise
(`stressMu = 1` for `r ≤ 1`), whose integrals are `remB_budget` and `chordBudgetU`. -/
theorem frozen_level_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
      (∫⁻ ρ in Icc (1 / 2 : ℝ) 1, ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s ρ i j e then
          ∑ b ∈ c.frames, ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j) else 0) ≤
        ENNReal.ofReal (C * (p.lam * (budgetB p a s + p.k * budgetE a s) + chordBudgetU p a P H s c)) := by
  sorry

/-- (B11) Assembly of `transition_correction_bound`: `transitionIntegral = (1+1/(2-σ)) ell ∑_{i<j} ∫ θ'(r)⟨W,n⟩ ciSum`
(`transition_eq`, `Finset.sum_comm`); `B4` with `M = C_I` (unmatched: `ell k² 2Cθ C_I ≤ C λ k²`); complete excursions split
into shallow (`B6`, `B7`), deep with a fast endpoint (`B1`: `|ΔI| ≤ 2 C_I`, then `B8`: `≲ budgetW`), deep retained (`B9a-d`, `B10`:
`C_1 ℓ ∫ρ levelBudget ≤ C excursionBudget`, since the retained set at level `ρ` with the test `c` is part of the `sSup` family
and `θ' ≤ Cθ`).  Constants: `C = C(σ,B,α)` only through `B7`. -/
theorem transition_correction_bound_assembly (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma = sigma → p.extBound = B → StressData p a →
      ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      |transitionIntegral p a P H s c| ≤
        C * (p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
          p.lam * budgetB p a s + chordBudgetU p a P H s c + (excursionBudget p a s).toReal) +
        alpha * (actionFamily p a P H s c).toReal := by
  sorry

end PartB

/-! ## Part C. `stress_action_bound` (D3a).  No pressure bound is used anywhere in this part. -/

section PartC
variable {n d : ℕ}

/-- (C1) All budget terms are nonnegative, so `k ≤ budgetZ` and every term is `≤ budgetZ`. -/
theorem budgetZ_ge (p : StressParams) (a : StressPaths n) (ha : StressData p a) {s : ℝ} (hs : s ∈ Icc 0 p.T) :
    (p.k : ℝ) ≤ budgetZ p a s ∧ 0 ≤ budgetZ p a s ∧ budgetW p a s ≤ budgetZ p a s ∧ budgetT p a s ≤ budgetZ p a s ∧
      p.lam * budgetB p a s ≤ budgetZ p a s ∧ (excursionBudget p a s).toReal ≤ budgetZ p a s := by
  sorry

/-- (C2) Real absorption: `0 ≤ A`, `A ≤ K + A/2 + κ A`, `κ ≤ 1/4` give `A ≤ 4 K`. -/
theorem absorb_aux {A K κ : ℝ} (hA : 0 ≤ A) (hκ : κ ≤ 1 / 4) (h : A ≤ K + A / 2 + κ * A) : A ≤ 4 * K := by
  sorry

/-- (C3) Per-test inequality from the three open bounds with `α = 1/4` each.  `A := (actionFamily).toReal` is finite by
`action_facts`.  `pair_correction_bound (α = 1/4)` gives `A ≤ C(k + λk² + W + T + λB + U) + A/4 + |trans|`;
`transition_correction_bound (α = 1/4)` gives `|trans| ≤ C(λk² + W + T + λB + U + Ebud) + A/4`;
`stress_chord_bound` gives `U ≤ C(λ k A + λ(k² + B + kE) + W)`; `budgetE_le` gives `E ≤ B k`.  With `κ = C λ k ≤ C N^{-Δ} ≤ 1/4`
for `N ≥ N₀`, `absorb_aux` yields the claim.  NO pressure/line/plane bound (D10-D12) enters. -/
theorem action_le_budgetZ (D Delta sigma B : ℝ) (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma)
    (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid → (actionFamily p a P H s c).toReal ≤ C * budgetZ p a s := by
  sorry

/-- (C4) The supremum: `stressJ = k + sSup {actionFamily}`; each member is `≤ ofReal (C Z)` (finite by `action_facts`, `C3`), so
`sSup_le`, and `k ≤ Z` (`C1`): `stressJ ≤ ofReal ((1 + C) Z) < ⊤`.  Also `k ≤ (stressJ).toReal` since `stressJ < ⊤` and
`ENNReal.toReal_mono`. -/
theorem stress_action_bound_assembly (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, stressJ p a s ≤ ENNReal.ofReal (C * budgetZ p a s) ∧
        stressJ p a s < ⊤ ∧ (p.k : ℝ) ≤ stressJReal p a s := by
  sorry

end PartC

/-! ## Part D. `growing_work_bound` (D14) and `removable_work_bound` (D15) -/

section PartD
variable {n d : ℕ}

/-- The chord point `(x_u, v_u) = ((1-u) x_j + u x_i, (1-u) v_j + u v_i)` at time `t`. -/
noncomputable def chordPt (a : StressPaths n) (t : ℝ) (i j : Fin n) (u : ℝ) : Phase :=
  (chord u (a.x t i) (a.x t j), chord u (a.v t i) (a.v t j))

/-- `⟨n, D_v²g(t, x_u, v_u) n⟩` with `n = relN`. -/
noncomputable def hessNN (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) (u : ℝ) : ℝ :=
  inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (relN a t i j))

/-- The scalar of III:eq:scalar without `c(r)`: `K(t) = ψ(w) ∫_0^1 ⟨n, D_v²g n⟩ du`. -/
noncomputable def scalarK (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  stressPsi (relV a t i j) * ∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u

/-- Explicit `t`-derivative of `scalarK` (chain rule along `t ↦ (t, x_u, v_u)`, whose derivative is `(1, (v_u, v_u'))`,
`v_u' = (1-u) acc_j + u acc_i`, and `n' = r⁻¹ perpV`):
`ψ'[w'] ∫ hessNN + ψ ∫ (D_{(t,z)}[D_v²g](1,(v_u, v_u'))[n,n] + 2 ⟨D_v²g n, n'⟩)`. -/
noncomputable def scalarKDeriv (p : StressParams) (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ stressPsi (relV a t i j) (dimAccel p a t i - dimAccel p a t j) *
      (∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u) +
    stressPsi (relV a t i j) * ∫ u in Icc (0 : ℝ) 1,
      (inner ℝ (relN a t i j)
          (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, chordPt a t i j u)
            (1, (chord u (a.v t i) (a.v t j), chord u (dimAccel p a t i) (dimAccel p a t j))) (relN a t i j)) +
        2 * inner ℝ (velHess g t (chordPt a t i j u) (relN a t i j)) ((relR a t i j)⁻¹ • perpV a t i j))

/-- (G1) The growing sum is bounded by the full nonnegative sum (all pairs; `m t ⊆ univ`). -/
theorem growingImpulse_le_full (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (m : ℝ → Finset (Fin n)) (hm : GrowingList p m) :
    growingImpulse p a m ≤ ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ := by
  sorry

/-- (G2) The full impulse (all pairs, `s = T`) is `≤ C √λ k²` when `J ≤ K k`.  Slow shells: on `u/2 < r ≤ u` Cauchy-Schwarz with
`stress_line_fast` (first item) and `stress_line_mix` (`∫∑ a_i ≥ ...` since `a_i b_i ≥ a_i`): `≤ C F(u) (J²/F(u))^{1/2} (u J²)^{1/2}`;
dyadic sum of `√(u F(u))` is `O(√λ)` (`F = λ min(u^{1-σ}, u^{-2})`); shells `u < N^{-C_*}` cost `≤ C λ k³ T N^{-C_*a}`-type
(`C_* a > 4D + 1`); fast pairs `≤ budgetW ≤ C L λ J²` (`stress_three_budgets`) and `L √λ ≤ 1` for `N ≥ N₀`. -/
theorem full_impulse_bound (D Delta sigma B K : ℝ) (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma)
    (hsigma' : sigma < 1) (hB : 0 ≤ B) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      stressJ p a p.T < ⊤ → stressJReal p a p.T ≤ K * p.k →
      (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖) ≤
        C * Real.sqrt p.lam * (p.k : ℝ) ^ 2 := by
  sorry

/-- (G3) Interpolation along the chord (FTC for the `C¹` map `u ↦ ∇_v g(t, x_u, v_u)`):
`D_vg(x_i,v_i) - D_vg(x_j,v_j) = ∫_0^1 (D_x[D_v g](x_u,v_u)[x_i - x_j] + D_v²g(x_u,v_u)[v_i - v_j]) du`,
so `⟨n, ·⟩` splits into a spatial and a velocity part (the path `u ↦ (x_u, v_u)` is the free flow direction `(v_u, ·)` in `t`, which is why
the point is `(x_u, v_u)` and not `(x_i, v_u)`). -/
theorem chord_interpolation (g : ℝ × Phase → ℝ) (hg : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2))
    (t : ℝ) (zi zj : Phase) :
    velGrad g t zi - velGrad g t zj =
      ∫ u in Icc (0 : ℝ) 1,
        (fderiv ℝ (fun x : Pos => velGrad g t (x, chord u zi.2 zj.2)) (chord u zi.1 zj.1) (zi.1 - zj.1) +
          velHess g t (chord u zi.1 zj.1, chord u zi.2 zj.2) (zi.2 - zj.2)) := by
  sorry

/-- (G4) Spatial term: `‖D_x D_vg‖ ≤ C_g/(1+T)`, `r F(r) ≤ λ`, `n ≤ k`, `∫_0^T dt/(1+T) ≤ 1`:
`|∫ ∑_{i<j ∈ m} F ⟨n, ∫_u D_x D_vg[relX]⟩| ≤ C_g λ k²`. -/
theorem growing_spatial_term (p : StressParams) (a : StressPaths n) (ha : StressData p a) (m : ℝ → Finset (Fin n))
    (hm : GrowingList p m) {Cs : ℝ} (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
        inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
          (chord u (a.x t i) (a.x t j)) (relX a t i j))| ≤ Cs * p.lam * (p.k : ℝ) ^ 2 := by
  sorry

/-- (G5) The `1 - ψ` part of the velocity term costs `budgetW`: `‖D_v²g‖ ≤ C_g`, `1 - ψ(w) ≠ 0 ⇒ ‖w‖ ≥ 10`,
then `min 1 ‖w‖ = 1`. -/
theorem growing_fast_part (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) :
    ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤ Cs * budgetW p a p.T := by
  sorry

/-- (G6) Transverse part: `F ψ(w) ‖w^⊥‖ ≤ F ‖w^⊥‖ 1_{‖w‖ ≤ 1} + F ‖w‖ min(1,‖w‖) 1_{1 < ‖w‖ ≤ 11}`, so
`∫ ∑_{i<j} F ψ ‖perpV‖ ≤ budgetT + budgetW` (all pairs, `s = T`). -/
theorem transverse_budget (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ ≤
      budgetT p a p.T + budgetW p a p.T := by
  sorry

/-- (G7) Radial integration by parts on the membership interval `[t₀,T]` of one pair (`c = correctionC p 1`, `deriv c = -F +
(1+1/(2-σ)) λ θ'`, `correction_primitive_facts`): with `K = scalarK`, `r' = ⟨n, relV⟩`,
`∫_{t₀}^T F r' K = c(r(t₀)) K(t₀) - c(r(T)) K(T) + ∫ c(r) K' + (1+1/(2-σ)) λ ∫ θ'(r) r' K`.
Needs: `K` absolutely continuous (`vel_ode`, `pos_ode`, `ContDiff` of `velHess`), `c` is `C¹` on `Ioi 0`. RISK (AC plumbing, 140). -/
theorem radial_ibp (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ} (g : ℝ × Phase → ℝ)
    (hg : StressScore p Cs g) (i j : Fin n) (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 p.T) :
    ∫ t in Icc t₀ p.T, dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j =
      correctionC p 1 (relR a t₀ i j) * scalarK g a t₀ i j - correctionC p 1 (relR a p.T i j) * scalarK g a p.T i j +
        (∫ t in Icc t₀ p.T, correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) +
        (1 + 1 / (2 - p.sigma)) * p.lam * ∫ t in Icc t₀ p.T, deriv stressTheta (relR a t i j) *
          inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j := by
  sorry

/-- (G8) Radial remainder: `|c(r)| ≤ 12 r F ≤ 24 λ μ(r)` (`correction_primitive_facts`, `force_vs_mu`) and
`|scalarKDeriv| ≤ C_g (1/(1+T) + 1_{‖w‖≤11} (|a_i|+|a_j|) + 1_{‖w‖ ≤ 11} ‖perpV‖/r)` (StressScore: free derivative `≤ C/(1+T)` by `(1+T)‖(∂_t + v∂_x)D_v²g‖`,
`‖D_v³g‖` for the acceleration, `‖D_v²g‖` for `n'`): the costs are `λ k²` (the `1/(1+T)` part, `r F ≤ λ`), `λ (B + kE)` (`stress_chord_bound` first
conjunct with `H = 1`), and `T + W` (`transverse_budget`).  Sum over all pairs bounds the growing sum (nonnegativity). -/
theorem radial_remainder_budget (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ), StressScore p Cs g →
      (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
        |correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j|) ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) := by
  sorry

/-- (G9) Transition at the growing level: `|∑_{i<j} (1+1/(2-σ)) λ ∫_{membership} θ'(r) r' K| ≤ C C_g (λ k² + T + W + λ(B+kE) + Ebud)`.
Same pipeline as `transition_correction_bound` for one scalar `K` instead of `∑_b I_b`: signed coarea on the membership interval
(`pair_level_formula` style, at most two unmatched crossings per pair and level, cost `2Cθ C_g λ` per pair); shallow excursions
(`shallow_part_le`, `|K'| ≲ C_g(1/(1+T) + |a_i| + |a_j| + |perpV|/r)`); deep with a fast endpoint (`fast_endpoint_excursions`); deep retained
(`K(e.2) - K(e.1)` = direction change `≤ C_g excursionDirection` plus the frozen-direction integral `≲ C_g(1/(1+T) + |a_i|+|a_j|)`;
`λ ∫ρ ∑_e excursionDirection ≤ excursionBudget` with the valid test `c = ⟨∅, 0⟩` and `H = 1`).  The excursions of a pair restricted to
`[t₀,T]` are complete deep excursions of the pair on `[0,T]` (local conditions), so `Y₀` bounds them. -/
theorem growing_transition_budget (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ), StressScore p Cs g →
      |(1 + 1 / (2 - p.sigma)) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j| ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) := by
  sorry

/-- (G10) Endpoint costs: each pair enters `m` once (monotone `m`), `|c(r)| ≤ 12 λ`, `|K| ≤ C_g`, so the boundary terms of
`radial_ibp` sum to `≤ 24 C_g λ k²`. -/
theorem growing_endpoint_cost (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 p.T) :
    |correctionC p 1 (relR a t₀ i j) * scalarK g a t₀ i j| ≤ 12 * p.lam * Cs := by
  sorry

/-- (G11) Budget form of the signed work (all inputs of `D14` except the size of the budgets):
`|signedGrowingWork| ≤ C C_g (λ k² + T + W + λ(B + kE) + Ebud)` at `s = T` (assembly of `G3`-`G10`). -/
theorem growing_work_budget_form (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ), StressScore p Cs g →
      |signedGrowingWork p a m g| ≤
        C * (1 + Cs) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) := by
  sorry

/-- (G12) Assembly of `growing_work_bound`.  `stress_continuation` gives `budgetZ < 2k`, `J ≤ 2 C₀ k` for all `s ∈ [0,T]`;
`stress_three_budgets`: `B ≤ C L J²`, `W ≤ C L λ J²`, `T ≤ C √λ J^{3/2}`; `prefixInput` at `s = T` (hypothesis `budgetZ ≤ 2k`
holds): `Ebud ≤ C N^{δ'} (√λ J^{3/2} + λ J²)`; `E ≤ B k`; `λ B ≤ C L λ J²`.  First conjunct: `G1`, `G2` with `K = 2 C₀`. -/
theorem growing_work_bound_assembly (D Delta sigma B delta' Cinput Cscore : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta / 2)
    (hC : 0 < Cinput) (hscore : 0 ≤ Cscore) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      growingImpulse p a m ≤ C * Real.sqrt p.lam * (p.k : ℝ) ^ 2 ∧
      ∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        |signedGrowingWork p a m g| ≤ C * workScale p delta' := by
  sorry

/-! ### Removable bumps (D15) -/

/-- `β_α` evaluated in free coordinates at the chord point at time `t`. -/
noncomputable def bumpAtChord (p : StressParams) (a : StressPaths n) (b : RemovableBumps) (α : Fin b.m) (t : ℝ)
    (i j : Fin n) (u : ℝ) : ℝ :=
  positiveBump (freeCoordinate p.T t (chordPt a t i j u) - b.center α)

/-- Jump cost at the removal `α` (`C λ μ(r) ψ(w) ∫β` summed over the pairs present). -/
noncomputable def removalJump (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (b : RemovableBumps)
    (α : Fin b.m) : ℝ :=
  p.lam * ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
    stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
      ∫ u in Icc (0 : ℝ) 1, bumpAtChord p a b α (b.removal α) i j u

/-- Removed value of the majorant: `β_α` at the labels present at their removal. -/
noncomputable def removedValue (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (b : RemovableBumps)
    (α : Fin b.m) : ℝ :=
  ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate p.T (b.removal α) (a.x (b.removal α) i, a.v (b.removal α) i) -
    b.center α)

/-- (R1) Packing: `∑_α β(z - z_α) ≤ C_pack` for centres at distance `≥ 1` (balls of radius `1/2` are disjoint, `β(z - z_α) ≤
e^{-|z - z_α|}`... sum over a `1`-separated set in `ℝ⁶`; `Phase` norm comparison). -/
theorem bump_packing :
    ∃ Cpk : ℝ, 0 < Cpk ∧ ∀ (m : ℕ) (center : Fin m → Phase),
      (∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (center i - center j)) →
      ∀ z : Phase, ∑ i, positiveBump (z - center i) ≤ Cpk := by
  sorry

/-- (R2) Bounds of `bump_i` and its free-coordinate derivatives by the majorant, uniformly:
the five quantities of `StressScore` for `removableTest` and `removableMajorant` at a time `t ∈ [0,T]` which is not a removal time
are `≤ C C_bump` resp. `≤ C` (`bump` supported in the ball of radius `20`, `positiveBump ≥ e^{-√401}` there, the chain rule for
`z = ((x - t v)/T, v)` costs factors `t/T ≤ 1` and `1/T ≤ 1`; `(∂_t + v·∇_x)` annihilates functions of `z`; `T ≥ k ≥ 1`; `bump_packing`). -/
theorem removable_slice_score :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Cb : ℝ) (b : RemovableBumps), 1 ≤ p.T → 0 ≤ Cb → b.Valid p Cb →
      ∀ t ∈ Icc 0 p.T, (∀ α, t ≠ b.removal α) → ∀ z : Phase,
        (‖velHess (removableTest p b) t z‖ + ‖fderiv ℝ (fun v => velHess (removableTest p b) t (z.1, v)) z.2‖ +
          (1 + p.T) * (‖fderiv ℝ (fun x => velGrad (removableTest p b) t (x, z.2)) z.1‖ +
            ‖fderiv ℝ (fun y : ℝ × Phase => velHess (removableTest p b) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤ C * (1 + Cb)) ∧
        (‖velHess (removableMajorant p b) t z‖ + ‖fderiv ℝ (fun v => velHess (removableMajorant p b) t (z.1, v)) z.2‖ +
          (1 + p.T) * (‖fderiv ℝ (fun x => velGrad (removableMajorant p b) t (x, z.2)) z.1‖ +
            ‖fderiv ℝ (fun y : ℝ × Phase => velHess (removableMajorant p b) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤ C) := by
  sorry

/-- (R3) Budget form with jumps: the proof of `G11` run on the removal-free intervals `[t_s, t_{s+1}]` (on each of them
`removableTest`, `removableMajorant` coincide with a global `C³` function, in `StressScore` by `R2`) and summed.  Interval boundary
terms `c(r)K` cancel except for the jump of `K` at a removal, `|c(r)| ≤ 24 λ μ(r)`, `|ΔK| ≤ C ψ ∫ β` (the jump of `D_v²g` is the removed
bump's Hessian, `≤ C β`); in the transition part, for `μ = 1`, the removal meets at most one excursion per pair and level
(`DeepExcursion` interiors disjoint), levels at which `r(t_α) = ρ` are null.  Valid for `g = removableTest` and `g = removableMajorant`.
RISK: this is the longest lemma; split by the writer into (a) generalise `G7`-`G10` to a `JumpScore`, (b) the jump term. -/
theorem removable_budget_form (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → (p.k : ℝ) ≤ p.T → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ b : RemovableBumps, b.Valid p Cb →
      |signedGrowingWork p a m (removableTest p b)| + |signedGrowingWork p a m (removableMajorant p b)| ≤
        C * (1 + Cb) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * ∑ α, removalJump p a m b α := by
  sorry

/-- (R4) Counting the jumps: (i) pairs with `r > T` contribute `≤ C λ k³ / T ≤ C λ k²` (`μ(r) ≤ 2/(1+r)`, `k ≤ T`);
(ii) `r ≤ T` and `ψ ≠ 0` give `‖w‖ ≤ 11`, `|z_u - z_i| < 17` in free coordinates (`t_α ≤ T`), and `β` changes by at most `e^{17}` ( `log β` is
`1`-Lipschitz), so the sum is `≤ C λ k · ∑_α removedValue` (at most `k` partners per label). -/
theorem removal_jump_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a → (p.k : ℝ) ≤ p.T →
      ∀ (m : ℝ → Finset (Fin n)) (b : RemovableBumps), b.m ≤ p.k → (∀ α, b.removal α ∈ Icc 0 p.T) →
      ∑ α, removalJump p a m b α ≤ C * (p.lam * (p.k : ℝ) ^ 2 + p.lam * p.k * ∑ α, removedValue p a m b α) := by
  sorry

/-- (R5) `Q₊ := ∑_α removedValue ≤ C (k + E_B + |Z_B(g₊)|)`: the sum `S(t) = ∑_{i ∈ m t} g₊(t, x_i, v_i)` has
`dS/t = ∑ ⟨∇_v g₊, v̇_i - ∑_j F n⟩ + ∑_{i<j} F ⟨n, ∇_vg₊(i) - ∇_vg₊(j)⟩` (free flow kills `∂_t + v ∂_x`), `|∇_v g₊| ≤ C` (R2),
`S ≥ 0`, each label enters once and contributes `≤ C` at entry; removals only look at values already counted. -/
theorem removed_value_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ (b : RemovableBumps) (Cb : ℝ), b.Valid p Cb →
      ∑ α, removedValue p a m b α ≤
        C * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (removableMajorant p b)|) := by
  sorry

/-- (R6) Real absorption for the removal loop: `Z ≤ R + c1 κ (k + E + Z)` (`κ = λ k`, `c1 κ ≤ 1/2`) gives
`Z ≤ 2 R + 2 c1 κ (k + E)`; the last term is `O(λ k²)` because `E ≤ C_ext k`. -/
theorem absorb_removal {Z R k E c1 κ : ℝ} (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hk : 0 ≤ k) (hE : 0 ≤ E) (hc : 0 ≤ c1)
    (hκ : 0 ≤ κ) (hhalf : c1 * κ ≤ 1 / 2) (h : Z ≤ R + c1 * κ * (k + E + Z)) : Z ≤ 2 * R + 2 * (c1 * κ) * (k + E) := by
  sorry

/-- (R7) Assembly of `removable_work_bound`: `R3` with `R4`, `R5`, `R6` (`Cλk ≤ 1/2` for `N ≥ N₀`), then the budgets as in `G12`
(`T ≥ k` for `R2`'s `1 ≤ T`, `growingExterior ≤ Cext k`). -/
theorem removable_work_bound_assembly (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta / 2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k : ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext * p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C * workScale p delta' := by
  sorry

end PartD

end RepulsiveChaos.StressRest
