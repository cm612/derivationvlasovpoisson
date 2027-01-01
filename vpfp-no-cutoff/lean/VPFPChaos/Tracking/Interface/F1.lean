module

public import VPFPChaos.Tracking.Statements
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface F1: stopping time, energy, initial restriction and the last three stops

This file states the target of block F1 of `PLAN.md` (frozen TeX lines 194--216) as
`trkF1All : Prop` in the namespace `VPFPChaos.Tracking.Interface`.

It also contains the F-family helper definitions: the scales `L, a, B, J`, the mollifier
and the mollified kernel `K_a`, the `N`-scaled force of an `n`-particle subsystem, the
initial restriction, the truncated energy, the stopping time `τ`, the indicator `χ`, and
the last three stop conditions.

The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos.Tracking CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `L(N) = log(e + N)`. -/
noncomputable def trkF1_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- The smooth scale `a = (L^2 / N)^(1/3)` of the stopped hierarchy. -/
noncomputable def trkF1_a (N : ℕ) : ℝ :=
  ((trkF1_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- The stopping level `B = a exp(b L^{1/3})`. -/
noncomputable def trkF1_B (b : ℝ) (N : ℕ) : ℝ :=
  trkF1_a N * Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ))

/-- The fixed spatial exponent `J = 2 + 2/(m - 3)`, which satisfies `J > 1 + 2/(m - 3)`. -/
noncomputable def trkF1_J (m : ℝ) : ℝ :=
  2 + 2 / (m - 3)

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkF1_Mollifier (φ : Pos → ℝ) : Prop where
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
noncomputable def trkF1_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * ψ`. -/
noncomputable def trkF1_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- The scalar convolution `φ_a * φ_a`. -/
noncomputable def trkF1_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkF1_phiA φ a (y - z) * trkF1_phiA φ a z

/-- The mollified kernel `K_a = K * φ_a * φ_a`. -/
noncomputable def trkF1_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkF1_kernelConv (fun y => trkF1_phi2 φ a y) x

/-- The `N`-scaled force of an `n`-particle subsystem: `(1/N) ∑_{j ≠ i} K(X_i - X_j)`. -/
noncomputable def trkF1_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force.
Its shape is exactly that of the frozen `IsSol`: no extra start field is imposed, and at
`t = 0` the velocity equation retains the term `Real.sqrt (2 * ν) • noiseAt (w i) 0`. -/
structure trkF1_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkF1_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` as an extended nonnegative number, `⊤` at `x = 0`. -/
noncomputable def trkF1_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- The initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i - X_j|^{-1} ≤ M_0`. -/
noncomputable def trkF1_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkF1_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- The truncated energy `ℰ = N^{-1} ∑ |V_i|^2 + 2 N^{-2} ∑_{i<j} |X_i - X_j|^{-1}`. -/
noncomputable def trkF1_energy (N : ℕ) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z t i).2‖ ^ 2)
    + 2 * ((N : ℝ≥0∞) ^ 2)⁻¹
      * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_invLen ((Z t i).1 - (Z t j).1)

/-- The fixed-noise reference field `D_t = K_a * μ_t - E_t`, evaluated at `x`. -/
noncomputable def trkF1_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkF1_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkF1_D φ a N E Z t (Z t i).1

/-- The stopping conditions other than the initial restriction. -/
def trkF1_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkF1_B b N ≤ ‖trkF1_c φ (trkF1_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkF1_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: `0` if the initial restriction fails, otherwise the first time in
`[0,T]` where a stop condition holds, and `T+1` if no stop occurs on `[0,T]`. -/
noncomputable def trkF1_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkF1_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkF1_bad φ m N b E Z t}
    else T + 1

/-- The indicator `χ_t = 1_{t < τ}`. -/
noncomputable def trkF1_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkF1_tau φ m N b M0 T E Z then 1 else 0

/-- Event that one of the last three stop conditions holds at some time in `[0,T]`. -/
def trkF1_lastBad (m : ℝ) (N : ℕ) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkF1_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- **Block F1** (TeX lines 194--216): initial restriction loss `O(1/N)`, energy bound
`E sup_{s≤T} ℰ(s) ≲ 1` (hence global existence without collisions), and the last three
stops cost `O(1/N)`.

The constants `M0, C` depend on `T, C0, m, κ` and on the fixed mollifier `φ` (not on
`N, ν, n, fIn, W, E, γ, Z, b`). The diffusivity ranges over `0 ≤ ν ≤ 1`, as in the main
theorem; no lower range assumption is needed for F1. -/
def trkF1All : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkF1_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ (n : ℕ) (_hn : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
            (_hnN : (n : ℝ) ≤ (N : ℝ)),
          -- global existence without collisions for almost every sample
          (∃ Z : Config n × Noise n → ℝ → Config n,
              ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) ∧
          -- initial restriction fails with probability O(1/N)
          (sampleLaw n fIn W) {ω : Config n × Noise n |
              ¬ trkF1_initOK N M0 (fun i : Fin n => (ω.1 i).1)}
            ≤ ENNReal.ofReal (C / (N : ℝ)) ∧
          -- energy maximal estimate
          (∀ Z : Config n × Noise n → ℝ → Config n,
              (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
              ∫⁻ ω, (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t)
                  ∂(sampleLaw n fIn W) ≤ ENNReal.ofReal C) ∧
          -- the last three stops cost O(1/N)
          (∀ Z : Config n × Noise n → ℝ → Config n,
              (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
              (sampleLaw n fIn W) {ω : Config n × Noise n |
                  trkF1_initOK N M0 (fun i : Fin n => (ω.1 i).1) ∧
                  ∃ t ∈ Icc (0 : ℝ) T, trkF1_lastBad m N (Z ω) t}
                ≤ ENNReal.ofReal (C / (N : ℝ)))

end VPFPChaos.Tracking.Interface
