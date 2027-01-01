module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.RefData
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Interface V3: exchange of two particles (`eq:swap`)

This file states the target of block V3 of `VPFP-tracking.tex`
(L513--557): for the stopped `n`-particle bath with factor `1/N`,
the mean-field vector measure
`H_t = E[χ_t (F_1 - E_t(X_1)) δ_{Z_1}]` satisfies
`‖d(H_t - b_t f_t)/dω_t‖_{L²(ω_t)} ≲ ℓ ν^{-1/6}`,
where `b_t = K * (σ_t - ρ_t)`, `ω_t = (w + f_t) dz`,
`w(z) = ⟨x⟩^{-m} e^{-λ_* |v|²}`, and `f_t` is the phase density of the
reference process at time `t`.

The derivative is represented explicitly by a vector density `g : Phase → Pos`
satisfying the test-function identity against `ω_t`; the statement asserts the
`L²(ω_t)` bound for this density.  The file contains definitions only.

Main declarations: `trkV3Swap`, `trkV3All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `L(N) = log(e + N)`. -/
noncomputable def trkV3_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- `ℓ = N^{-1/3}`. -/
noncomputable def trkV3_ell (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- `a = (L²/N)^{1/3}`. -/
noncomputable def trkV3_a (N : ℕ) : ℝ :=
  ((trkV3_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `B = a exp(b L^{1/3})`. -/
noncomputable def trkV3_B (b : ℝ) (N : ℕ) : ℝ :=
  trkV3_a N * Real.exp (b * (trkV3_L N) ^ (1 / 3 : ℝ))

/-- The fixed spatial exponent `J = 2 + 2/(m-3)`, which satisfies `J > 1 + 2/(m-3)`. -/
noncomputable def trkV3_J (m : ℝ) : ℝ :=
  2 + 2 / (m - 3)

/-- `γ = (N ν²)^{-1/3}`. -/
noncomputable def trkV3_gamma (N : ℕ) (ν : ℝ) : ℝ :=
  ((N : ℝ) * ν ^ 2) ^ (-(1 / 3 : ℝ))

/-- `d = (N² ν)^{-1/3}`. -/
noncomputable def trkV3_d (N : ℕ) (ν : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * ν) ^ (-(1 / 3 : ℝ))

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkV3_Mollifier (φ : Pos → ℝ) : Prop where
  /-- Nonnegativity. -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- Radial symmetry. -/
  radial : ∃ f : ℝ → ℝ, ∀ x, φ x = f ‖x‖
  /-- Smoothness. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  /-- Support in the ball of radius `1/2`. -/
  support : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 1 / 2
  /-- Unit mass. -/
  integral : ∫ x, φ x = 1

/-- The rescaled mollifier `φ_a(x) = a^{-3} φ(x/a)`. -/
noncomputable def trkV3_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * ψ`. -/
noncomputable def trkV3_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- The scalar convolution `φ_a * φ_a`. -/
noncomputable def trkV3_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkV3_phiA φ a (y - z) * trkV3_phiA φ a z

/-- The mollified kernel `K_a = K * φ_a * φ_a`. -/
noncomputable def trkV3_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkV3_kernelConv (fun y => trkV3_phi2 φ a y) x

/-- The `N`-scaled force of an `n`-particle subsystem: `(1/N) ∑_{j ≠ i} K(X_i - X_j)`. -/
noncomputable def trkV3_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force. -/
structure trkV3_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkV3_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` as an extended nonnegative number, `⊤` at `x = 0`. -/
noncomputable def trkV3_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- The initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i - X_j|^{-1} ≤ M_0`. -/
noncomputable def trkV3_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkV3_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- The regular part `D_t = K_a * μ_t - E_t` of the force. -/
noncomputable def trkV3_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkV3_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkV3_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkV3_D φ a N E Z t (Z t i).1

/-- The stopping conditions other than the initial restriction. -/
def trkV3_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkV3_B b N ≤ ‖trkV3_c φ (trkV3_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkV3_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: `0` if the initial restriction fails, otherwise the first time in
`[0,T]` where a stop condition holds, and `T+1` if no stop occurs on `[0,T]`. -/
noncomputable def trkV3_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkV3_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkV3_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkV3_bad φ m N b E Z t}
    else T + 1

/-- The indicator `χ_t = 1_{t < τ}`. -/
noncomputable def trkV3_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkV3_tau φ m N b M0 T E Z then 1 else 0

/-- The spatial reference measure `ρ_t` of the law of `(γ t).1`. -/
noncomputable def trkV3_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- The phase law of the reference process `γ` at time `t`. -/
noncomputable def trkV3_refPhase (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Phase :=
  (oneLaw fIn W).map fun p => γ p t

/-- The phase density `f_t` of the reference process (Radon--Nikodym density with
respect to Lebesgue measure on `Phase`). -/
noncomputable def trkV3_f (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) (z : Phase) : ℝ :=
  (Measure.rnDeriv (trkV3_refPhase fIn W γ t) volume z).toReal

/-- The weight `w(z) = ⟨x⟩^{-m} e^{-λ_* |v|²}`. -/
noncomputable def trkV3_w (m lam : ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.1‖ ^ 2) ^ (-(m / 2 : ℝ)) * Real.exp (-(lam * ‖z.2‖ ^ 2))

/-- The reference measure `ω_t = (w + f_t) dz` on phase space. -/
noncomputable def trkV3_omega (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (m lam : ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity fun z =>
    ENNReal.ofReal (trkV3_w m lam z) + ENNReal.ofReal (trkV3_f fIn W γ t z)

/-- The mean-field field `b_t = K * (σ_t - ρ_t)` of the bath, pointwise in `x`. -/
noncomputable def trkV3_b (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) (x : Pos) : Pos :=
  (∫ ω, (trkV3_chi φ m N b M0 T E (Z ω) t) •
      ((N : ℝ)⁻¹ • ∑ j : Fin n, kC (x - (Z ω t j).1)) ∂(sampleLaw n fIn W))
    - ∫ y, kC (x - y) ∂(trkV3_rho fIn W γ t)

/-- The vector measure `H_t` acting on a phase test function `ψ`:
`⟨ψ, H_t⟩ = E[χ_t (F_1 - E_t(X_1)) ψ(Z_1(t))]`. -/
noncomputable def trkV3_Happly (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos)
    (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (i : Fin n) (t : ℝ)
    (ψ : Phase → ℝ) : Pos :=
  ∫ ω, (trkV3_chi φ m N b M0 T E (Z ω) t * ψ (Z ω t i)) •
      (trkV3_forceN N (Z ω t) i - E t (Z ω t i).1) ∂(sampleLaw n fIn W)

/-- **V3 target (`eq:swap`).** There is a vector density `g` of
`H_t - b_t f_t` with respect to `ω_t` whose `L²(ω_t)` norm is at most
`C ℓ ν^{-1/6}`. -/
def trkV3Swap : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkV3_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 →
        ∀ (lam : ℝ), 0 < lam → ∀ (CS : ℝ), 0 ≤ CS →
        ∀ (C₀' : ℝ), 0 < C₀' → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
        ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
        ∀ Z : Config n × Noise n → ℝ → Config n,
          (∀ᵐ ω ∂(sampleLaw n fIn W), trkV3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
        ∀ (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) T →
          ∃ g : Phase → Pos, Measurable g ∧
            (∀ ψ : Phase → ℝ, Measurable ψ → (∃ Mψ : ℝ, ∀ z, |ψ z| ≤ Mψ) →
              ∫ z, ψ z • g z ∂(trkV3_omega fIn W γ m lam t) =
                trkV3_Happly φ m N b M0 T E Z fIn W i t ψ -
                  ∫ z, (ψ z * trkV3_f fIn W γ t z) •
                    trkV3_b φ m N b M0 T E γ Z fIn W t z.1 ∂volume) ∧
            (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) ∂(trkV3_omega fIn W γ m lam t))
                ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (C * trkV3_ell N * ν ^ (-(1 / 6 : ℝ)))

/-- The exported bundle of block V3. -/
def trkV3All : Prop := trkV3Swap

end VPFPChaos.Tracking.Interface
