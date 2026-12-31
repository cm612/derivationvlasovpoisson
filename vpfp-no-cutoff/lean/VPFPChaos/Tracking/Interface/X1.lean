module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface X1: energy on the exceptional event and the path claim T2

This file states the targets of block X1 of `PLAN.md` (frozen TeX lines 730--740)
as `trkX1All : Prop`:

* the frozen headline claim `PathClaim` (T2, `eq:path`);
* the bound `E[1_{G^c} sup_{t <= T} E(t)] <= C N^{-1}` on the complement of the
  good event `G = {tau > T}`, where `tau` is the stopping time of Section 2
  (TeX lines 202--205) and `E(t)` is the energy of TeX line 208;
* the point bound `E[1_{G^c} e_i(T)] <= C N^{-1/2}`, where
  `e_i(T) = sup_{s <= T} d_i(s)` with `d_i = dev` of `Statements.lean`.

The stopping-time and mollifier definitions are copied verbatim from the F1
interface (with the block prefix `trkX1_` so that this file can be compiled
standalone, importing only the frozen `Statements.lean`).  The bundle is purely
a proposition (`def ... : Prop`); there are no proofs.

Main declarations: `trkX1_Mollifier`, `trkX1_tau`, `trkX1_energy`,
`trkX1Energy`, `trkX1Point`, `trkX1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- `L(N) = log(e + N)`. -/
noncomputable def trkX1_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- The smooth scale `a = (L^2 / N)^(1/3)`. -/
noncomputable def trkX1_a (N : ℕ) : ℝ :=
  ((trkX1_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- The stopping level `B = a exp(b L^{1/3})`. -/
noncomputable def trkX1_B (b : ℝ) (N : ℕ) : ℝ :=
  trkX1_a N * Real.exp (b * (trkX1_L N) ^ (1 / 3 : ℝ))

/-- The fixed spatial exponent `J = 2 + 2/(m - 3)`, which satisfies `J > 1 + 2/(m - 3)`. -/
noncomputable def trkX1_J (m : ℝ) : ℝ :=
  2 + 2 / (m - 3)

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkX1_Mollifier (φ : Pos → ℝ) : Prop where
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
noncomputable def trkX1_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * ψ`. -/
noncomputable def trkX1_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- The scalar convolution `φ_a * φ_a`. -/
noncomputable def trkX1_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkX1_phiA φ a (y - z) * trkX1_phiA φ a z

/-- The mollified kernel `K_a = K * φ_a * φ_a`. -/
noncomputable def trkX1_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkX1_kernelConv (fun y => trkX1_phi2 φ a y) x

/-- `|x|^{-1}` as an extended nonnegative number, `⊤` at `x = 0`. -/
noncomputable def trkX1_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- The initial inverse-distance restriction `max_i N^{-1} sum_{j != i} |X_i - X_j|^{-1} <= M_0`. -/
noncomputable def trkX1_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkX1_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- The truncated energy `E = N^{-1} sum |V_i|^2 + 2 N^{-2} sum_{i<j} |X_i - X_j|^{-1}`. -/
noncomputable def trkX1_energy (N : ℕ) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z t i).2‖ ^ 2)
    + 2 * ((N : ℝ≥0∞) ^ 2)⁻¹
      * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkX1_invLen ((Z t i).1 - (Z t j).1)

/-- The fixed-noise reference field `D_t = K_a * mu_t - E_t`, evaluated at `x`. -/
noncomputable def trkX1_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkX1_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkX1_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkX1_D φ a N E Z t (Z t i).1

/-- Event that one of the last three stop conditions holds at some time `t`. -/
def trkX1_lastBad (m : ℝ) (N : ℕ) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkX1_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping conditions other than the initial restriction. -/
def trkX1_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkX1_B b N ≤ ‖trkX1_c φ (trkX1_a N) N E Z t i‖)
    ∨ trkX1_lastBad m N Z t

/-- The stopping time `tau`: `0` if the initial restriction fails, otherwise the first time in
`[0,T]` where a stop condition holds, and `T+1` if no stop occurs on `[0,T]`. -/
noncomputable def trkX1_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkX1_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkX1_bad φ m N b E Z t}
    else T + 1

/-- `E[1_{G^c} sup_{t <= T} E(t)] <= C N^{-1}` on the complement of the good event
`G = {tau > T}` (TeX lines 733 and 205).  The constants `M0, b, L0, C` depend only on
`T, C0, m, kappa` and the fixed mollifier `phi`, not on `N, nu, fIn, W, E, gamma, Z`. -/
def trkX1Energy : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkX1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧ ∃ b : ℝ, 0 < b ∧ ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
            ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
              (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              IsData T C0 m κ ν fIn W E γ →
              ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
                ∫⁻ ω, Set.indicator
                    {ω : Config N × Noise N | trkX1_tau φ m N b M0 T E (Z ω) ≤ T}
                    (fun ω => ⨆ t ∈ Icc (0 : ℝ) T, trkX1_energy N (Z ω) t) ω
                  ∂(sampleLaw N fIn W)
                ≤ ENNReal.ofReal (C * (N : ℝ)⁻¹)

/-- `E[1_{G^c} e_i(T)] <= C N^{-1/2}`: the point estimate of TeX lines 738--740, where
`e_i(T) = sup_{s <= T} d_i(s)` and `d_i(s)` is `dev` from `Statements.lean`. -/
def trkX1Point : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkX1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧ ∃ b : ℝ, 0 < b ∧ ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
            ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
              (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              IsData T C0 m κ ν fIn W E γ →
              ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
                ∀ i : Fin N,
                  ∫⁻ ω, Set.indicator
                      {ω : Config N × Noise N | trkX1_tau φ m N b M0 T E (Z ω) ≤ T}
                      (fun ω => ⨆ s ∈ Icc (0 : ℝ) T, dev Z γ ω i s) ω
                    ∂(sampleLaw N fIn W)
                  ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 2 : ℝ)))

/-- **Block X1.** The frozen path claim `PathClaim` (T2), followed by the two
exceptional-event bounds of TeX lines 733 and 738--740. -/
def trkX1All : Prop := PathClaim ∧ trkX1Energy ∧ trkX1Point

end VPFPChaos.Tracking.Interface
