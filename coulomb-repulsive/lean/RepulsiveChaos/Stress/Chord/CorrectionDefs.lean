module

public import RepulsiveChaos.Stress.Chord.Budget

/-! # Part F. D5 definitions of the correction functional (blueprint items F-defs). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

section D5
variable {n d : ℕ}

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

/-- `Φ1 = ∑_i ⟨A_b(V_i), ∇φ(Z_i)⟩`. -/
noncomputable def corrPhi1 (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) : ℝ :=
  ∑ i, inner ℝ (locA P b (scaledV a H τ i)) (gradient φ (frameZ a P H τ b i))

/-- `Φ2 = ∑_{i<j} c(r_ij) ci_ij`. -/
noncomputable def corrPhi2 (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, correctionC p H (scaledR a H τ i j) * correctionIntegrand a P H τ c b i j

/-- `Φ_b = Φ1 + Φ2`. -/
noncomputable def corrPhi (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  corrPhi1 a P H τ b (c.test b) + corrPhi2 p a P H τ c b

/-- The pair part of `Φ_b'`: force term, `c' r' ci`, `c ci'`. -/
noncomputable def pairDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  scaledForce p a H τ i j *
      (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
          (gradient (c.test b) (frameZ a P H τ b i)) -
        inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
          (gradient (c.test b) (frameZ a P H τ b j))) +
    deriv (correctionC p H) (scaledR a H τ i j) *
        inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) * correctionIntegrand a P H τ c b i j +
      correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j

/-- The external-force part of `Φ1'`. -/
noncomputable def extDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  ∑ i, inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) ((H ^ 2)⁻¹ • a.f (τ / H) i))
    (gradient (c.test b) (frameZ a P H τ b i))

/-- The explicit derivative of `Φ_b`. -/
noncomputable def corrDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) : ℝ :=
  (∑ i, kineticTerm a P H τ b (c.test b) i) + extDeriv p a P H τ c b +
    ∑ i, ∑ j ∈ Finset.Ioi i, pairDeriv p a P H τ c b i j

/-- One summand of the integrand of `transitionIntegral`. -/
noncomputable def transitionIntegrand (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  (corrC0 p) * ell p H *
    (deriv stressTheta (scaledR a H τ i j) * inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
      correctionIntegrand a P H τ c b i j)

/-- Weights `χ_i (1 + ‖V_i - b‖)` and `Θ_ij = ∫_0^1 χ_u (1 + ‖V_u - b‖) du`. -/
noncomputable def wtI (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) : ℝ :=
  frameChi a H τ b i * (1 + ‖scaledV a H τ i - frameVec b‖)

/-- `Θ_ij`. -/
noncomputable def thetaW (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) : ℝ :=
  ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)

/-- Remainder A: `ℓ μ ψ ∫ χ_u K_u du` (exactly the integrand of `chordBudgetU`). -/
noncomputable def remA (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  ell p H * (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
    ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * chordK a P H τ b φ i j u)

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

end D5

end RepulsiveChaos.StressChord
