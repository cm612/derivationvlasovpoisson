module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.BackwardRefData
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Interface V4: first marginal, mean field and the `TV` estimate (`T1`)

This file states the targets of block V4 of `VPFP-tracking.tex`
(L559--601): the equation of the first marginal with the loss measure `λ_t` of
mass `O((k+1)/N)`, the `L²` bound `‖σ_t‖₂ ≲ 1`, the Volterra estimate for
`‖b_t‖₂` and its consequence `sup_{t≤T}‖b_t‖₂ ≲ ℓ ν^{-1/6}`, the projection of
the drift change onto the tags, and finally the frozen headline claim `TVClaim`
(`T1`, `eq:tv`).

The terminal bundle `trkV4All` exposes `TVClaim` as its first literal conjunct.
The file contains definitions only, no proofs.

P3 migration: the data assumptions are `trkP3_RefData`, `trkV4FirstMarginal`
uses the canonical `S2` reference flow `trkV4_canonicalFlow` of the smooth field
`E` in place of an existentially chosen flow `G`, and the flow-derivative term
`gradient (trkV4_P W G ξ)` is controlled by the P3 `trkP3_Backward` hypothesis
for the canonical backward test `P_{s,t} ξ`.

Main declarations: `trkV4FirstMarginal`, `trkV4B2`, `trkV4Projection`,
`trkV4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `L(N) = log(e + N)`. -/
noncomputable def trkV4_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- `ℓ = N^{-1/3}`. -/
noncomputable def trkV4_ell (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- `a = (L²/N)^{1/3}`. -/
noncomputable def trkV4_a (N : ℕ) : ℝ :=
  ((trkV4_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `B = a exp(b L^{1/3})`. -/
noncomputable def trkV4_B (b : ℝ) (N : ℕ) : ℝ :=
  trkV4_a N * Real.exp (b * (trkV4_L N) ^ (1 / 3 : ℝ))

/-- The fixed spatial exponent `J = 2 + 2/(m-3)`, which satisfies `J > 1 + 2/(m-3)`. -/
noncomputable def trkV4_J (m : ℝ) : ℝ :=
  2 + 2 / (m - 3)

/-- `γ = (N ν²)^{-1/3}`. -/
noncomputable def trkV4_gamma (N : ℕ) (ν : ℝ) : ℝ :=
  ((N : ℝ) * ν ^ 2) ^ (-(1 / 3 : ℝ))

/-- `d = (N² ν)^{-1/3}`. -/
noncomputable def trkV4_d (N : ℕ) (ν : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * ν) ^ (-(1 / 3 : ℝ))

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkV4_Mollifier (φ : Pos → ℝ) : Prop where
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
noncomputable def trkV4_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * ψ`. -/
noncomputable def trkV4_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- The scalar convolution `φ_a * φ_a`. -/
noncomputable def trkV4_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkV4_phiA φ a (y - z) * trkV4_phiA φ a z

/-- The mollified kernel `K_a = K * φ_a * φ_a`. -/
noncomputable def trkV4_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkV4_kernelConv (fun y => trkV4_phi2 φ a y) x

/-- The `N`-scaled force of an `n`-particle subsystem: `(1/N) ∑_{j ≠ i} K(X_i - X_j)`. -/
noncomputable def trkV4_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force. -/
structure trkV4_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkV4_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` as an extended nonnegative number, `⊤` at `x = 0`. -/
noncomputable def trkV4_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- The initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i - X_j|^{-1} ≤ M_0`. -/
noncomputable def trkV4_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkV4_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- The regular part `D_t = K_a * μ_t - E_t` of the force. -/
noncomputable def trkV4_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkV4_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkV4_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkV4_D φ a N E Z t (Z t i).1

/-- The stopping conditions other than the initial restriction. -/
def trkV4_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkV4_B b N ≤ ‖trkV4_c φ (trkV4_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkV4_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: `0` if the initial restriction fails, otherwise the first time in
`[0,T]` where a stop condition holds, and `T+1` if no stop occurs on `[0,T]`. -/
noncomputable def trkV4_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkV4_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkV4_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkV4_bad φ m N b E Z t}
    else T + 1

/-- The indicator `χ_t = 1_{t < τ}`. -/
noncomputable def trkV4_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkV4_tau φ m N b M0 T E Z then 1 else 0

/-- The spatial reference measure `ρ_t` of the law of `(γ t).1`. -/
noncomputable def trkV4_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- The phase law of the reference process `γ` at time `t`. -/
noncomputable def trkV4_refPhase (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Phase :=
  (oneLaw fIn W).map fun p => γ p t

/-- The phase density `f_t` of the reference process. -/
noncomputable def trkV4_f (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) (z : Phase) : ℝ :=
  (Measure.rnDeriv (trkV4_refPhase fIn W γ t) volume z).toReal

/-- The weight `w(z) = ⟨x⟩^{-m} e^{-λ_* |v|²}`. -/
noncomputable def trkV4_w (m lam : ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.1‖ ^ 2) ^ (-(m / 2 : ℝ)) * Real.exp (-(lam * ‖z.2‖ ^ 2))

/-- The reference measure `ω_t = (w + f_t) dz`. -/
noncomputable def trkV4_omega (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (m lam : ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity fun z =>
    ENNReal.ofReal (trkV4_w m lam z) + ENNReal.ofReal (trkV4_f fIn W γ t z)

/-- The empirical spatial measure `N^{-1} ∑_j δ_{X_j}` of the bath. -/
noncomputable def trkV4_empX (N : ℕ) {n : ℕ} (z : Config n) : Measure Pos :=
  (N : ℝ≥0∞)⁻¹ • ∑ j : Fin n, Measure.dirac (z j).1

/-- The mean spatial measure `σ_t = E[χ_t N^{-1} ∑_j δ_{X_j(t)}]` of the bath. -/
noncomputable def trkV4_sigma (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : Measure Pos :=
  (sampleLaw n fIn W).bind fun ω =>
    ENNReal.ofReal (trkV4_chi φ m N b M0 T E (Z ω) t) • trkV4_empX N (Z ω t)

/-- The mean-field field `b_t = K * (σ_t - ρ_t)`. -/
noncomputable def trkV4_b (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) (x : Pos) : Pos :=
  (∫ ω, (trkV4_chi φ m N b M0 T E (Z ω) t) •
      ((N : ℝ)⁻¹ • ∑ j : Fin n, kC (x - (Z ω t j).1)) ∂(sampleLaw n fIn W))
    - ∫ y, kC (x - y) ∂(trkV4_rho fIn W γ t)

/-- The `L²` norm of a vector field on `ℝ³`. -/
noncomputable def trkV4_fieldL2 (F : Pos → Pos) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂volume) ^ (1 / 2 : ℝ)

/-- The `L²` norm of the density of a measure on `ℝ³`. -/
noncomputable def trkV4_measureL2 (μ : Measure Pos) : ℝ≥0∞ :=
  (∫⁻ x, (Measure.rnDeriv μ volume x) ^ (2 : ℕ) ∂volume) ^ (1 / 2 : ℝ)

/-- The `L²` norm of `b_t`. -/
noncomputable def trkV4_bNorm (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : ℝ≥0∞ :=
  trkV4_fieldL2 (trkV4_b φ m N b M0 T E γ Z fIn W t)

/-- A reference flow on `[s,t]` started at `s` from the phase `z` with fresh noise
increments. -/
structure trkV4_IsRefFrom (ν : ℝ) (E : ℝ → Pos → Pos) (s t : ℝ) (z : Phase)
    (w : C(ℝ≥0, Pos)) (γ : ℝ → Phase) : Prop where
  /-- Continuity on `[s,t]`. -/
  continuousOn : ContinuousOn γ (Icc s t)
  /-- Integrability of the field along the path. -/
  integrable : IntervalIntegrable (fun r => E r (γ r).1) volume s t
  /-- Initial value at `s`. -/
  start : γ s = z
  /-- Position integral equation. -/
  position : ∀ u ∈ Icc s t, (γ u).1 = z.1 + ∫ r in s..u, (γ r).2
  /-- Velocity integral equation. -/
  velocity : ∀ u ∈ Icc s t, (γ u).2 = z.2 + (∫ r in s..u, E r (γ r).1)
    + Real.sqrt (2 * ν) • (noiseAt w u - noiseAt w s)

/-- A two-parameter reference flow compatible with the reference paths `γ` of `IsData`. -/
structure trkV4_RefFlow (ν T : ℝ) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) : Prop where
  /-- Every `G s t z w` solves the reference equation on `[s,t]`. -/
  isRefFrom : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (z : Phase) (w : C(ℝ≥0, Pos)),
    trkV4_IsRefFrom ν E s t z w (G s t z w)
  /-- The terminal position is measurable in the fresh noise, so `trkV4_P` is a genuine
  Bochner expectation rather than a default value. -/
  aemeasurable : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
    AEMeasurable (fun w : C(ℝ≥0, Pos) => (G s t z w) t) W
  /-- At `s = 0`, for `oneLaw fIn W`-almost every input with zero-initialised noise,
  `G` agrees with `γ`. -/
  agrees : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 →
    ∀ t ∈ Icc (0 : ℝ) T, (G 0 t p.1 p.2) t = γ p t

/-- A `RefData` field is an `S2` reference field. -/
lemma trkP3_RefData_fieldData {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) :
    VPFPChaos.Tracking.S2.trkS2_FieldData T C₀ E where
  bounded := h.field_le
  lip := h.field_lip
  cont t _ := (trkP3_RefData_field_contDiff_x h t).continuous
  meas x := h.E_smooth.continuous.measurable.comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ => x))

/-- The canonical `S2` reference flow of a `RefData` field, in the two-parameter
path format of `trkV4_RefFlow`.  It is the deterministic flow of `E`, not an
existential choice, and replaces the arbitrary `G` of the frozen V4 interface. -/
noncomputable def trkV4_canonicalFlow {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hT : 0 ≤ T) (hν0 : 0 ≤ ν) :
    ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase :=
  VPFPChaos.Tracking.P3.trkP3_flowA4 (trkP3_RefData_fieldData hD) hT hν0

/-- The lower bound in `InRange` makes the diffusivity nonnegative. -/
lemma trkV4_nu_nonneg_of_inRange {L0 ν : ℝ} {N : ℕ} (h : InRange L0 ν N) :
    0 ≤ ν := by
  have hleft : 0 ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) *
      Real.exp (L0 * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) := by positivity
  exact le_trans hleft h.1

/-- The backward transition operator `P_{s,t}ξ(z) = E[ξ((G_{s,t}(z))_t)]`. -/
noncomputable def trkV4_P (W : Measure C(ℝ≥0, Pos))
    (G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase)
    (ξ : Pos → ℝ) (s t : ℝ) (z : Phase) : ℝ :=
  ∫ w : C(ℝ≥0, Pos), ξ ((G s t z w) t).1 ∂W

/-- The vector measure `H_t` paired with a vector field `Y`. -/
noncomputable def trkV4_Hvec (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (i : Fin n) (t : ℝ)
    (Y : Phase → Pos) : ℝ :=
  ∫ ω, (trkV4_chi φ m N b M0 T E (Z ω) t) *
      inner ℝ (trkV4_forceN N (Z ω t) i - E t (Z ω t i).1) (Y (Z ω t i))
    ∂(sampleLaw n fIn W)

/-- The test functional `λ_t(ξ)` of the first marginal equation. -/
noncomputable def trkV4_lambda (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase)
    (i : Fin n) (ξ : Pos → ℝ) (t : ℝ) : ℝ :=
  (1 - (n : ℝ) / (N : ℝ)) * (∫ x, ξ x ∂(trkV4_rho fIn W γ t))
    + ((n : ℝ) / (N : ℝ)) *
      ∫ ω, (if trkV4_tau φ m N b M0 T E (Z ω) ≤ t then
          trkV4_P W G ξ (trkV4_tau φ m N b M0 T E (Z ω)) t
            (Z ω (trkV4_tau φ m N b M0 T E (Z ω)) i)
        else 0) ∂(sampleLaw n fIn W)

/-- The probability `p_t = E[χ_t]` of survival of the bath up to time `t`. -/
noncomputable def trkV4_pR (φ : Pos → ℝ) (m : ℝ) (N : ℕ) {n : ℕ} (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.ofReal (trkV4_chi φ m N b M0 T E (Z ω) t)
    ∂(sampleLaw n fIn W)).toReal

/-- **V4 target (first marginal).** The first marginal equation for spatial tests,
the loss measure bound `mass(λ_t) = O((k+1)/N)`, and `‖σ_t‖₂ ≲ 1`.  The reference
flow is the canonical `S2` flow of the smooth `RefData` field `E`. -/
def trkV4FirstMarginal : Prop :=
  ∀ (T C0 m κ : ℝ), ∀ (hT : 0 < T), 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkV4_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 →
        ∀ (CS : ℝ), 0 ≤ CS → ∀ (C₀' : ℝ), 0 < C₀' → ∃ C : ℝ, 0 < C ∧
        ∀ (N k : ℕ), 2 ≤ N → 1 ≤ k → k ≤ N →
          ∀ (ν : ℝ), ∀ (hRange : InRange L0 ν N), k * trkV4_gamma N ν ≤ 1 →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          ∀ (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ),
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
          let G : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase :=
            trkV4_canonicalFlow hD hT.le (trkV4_nu_nonneg_of_inRange hRange)
          (∀ (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ ξ : Pos → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) ξ →
            (∃ R : ℝ, ∀ x : Pos, R < ‖x‖ → ξ x = 0) →
            trkP3_Backward ν t E (fun s z => trkV4_P W G ξ s t z)
              (fun s z => gradient (fun v : Pos => trkV4_P W G ξ s t (z.1, v)) z.2)) →
          trkV4_RefFlow ν T E γ fIn W G ∧
            ∀ Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k),
              (∀ᵐ ω ∂(sampleLaw (N - k) fIn W), trkV4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
              ((∀ (i : Fin (N - k)) (t : ℝ), t ∈ Icc (0 : ℝ) T →
                ∀ ξ : Pos → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ →
                  (∃ R : ℝ, ∀ x : Pos, R < ‖x‖ → ξ x = 0) →
                  (∫ x, ξ x ∂(trkV4_sigma φ m N b M0 T E Z fIn W t))
                    - (∫ x, ξ x ∂(trkV4_rho fIn W γ t)) =
                    (((N - k : ℕ) : ℝ) / (N : ℝ)) *
                      (∫ s in (0 : ℝ)..t, trkV4_Hvec φ m N b M0 T E Z fIn W i s
                        (fun z : Phase => gradient
                          (fun v : Pos => trkV4_P W G ξ s t (z.1, v)) z.2))
                    - trkV4_lambda φ m N b M0 T E γ Z fIn W G i ξ t) ∧
              (∀ (i : Fin (N - k)) (t : ℝ), t ∈ Icc (0 : ℝ) T →
                ∀ ξ : Pos → ℝ, (∀ x, |ξ x| ≤ 1) →
                  |trkV4_lambda φ m N b M0 T E γ Z fIn W G i ξ t| ≤
                    C * (((k : ℝ) + 1) / (N : ℝ))) ∧
              (∀ t : ℝ, t ∈ Icc (0 : ℝ) T →
                trkV4_measureL2 (trkV4_sigma φ m N b M0 T E Z fIn W t) ≤ ENNReal.ofReal C))

/-- **V4 target (`‖b_t‖₂`).** The Volterra inequality for `‖b_t‖₂` and its
consequence `sup_{t≤T} ‖b_t‖₂ ≲ ℓ ν^{-1/6}`. -/
def trkV4B2 : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkV4_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 →
        ∀ (CS : ℝ), 0 ≤ CS → ∀ (C₀' : ℝ), 0 < C₀' → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
        ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
        ∀ Z : Config n × Noise n → ℝ → Config n,
          (∀ᵐ ω ∂(sampleLaw n fIn W), trkV4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
          (∀ t : ℝ, t ∈ Icc (0 : ℝ) T →
            trkV4_bNorm φ m N b M0 T E γ Z fIn W t ≤
              ENNReal.ofReal (C * trkV4_ell N * ν ^ (-(1 / 6 : ℝ))) +
                ENNReal.ofReal C *
                  (∫⁻ s in Icc (0 : ℝ) t,
                    ENNReal.ofReal (t - s) * trkV4_bNorm φ m N b M0 T E γ Z fIn W s
                      ∂volume)) ∧
          (⨆ t ∈ Icc (0 : ℝ) T,
              trkV4_bNorm φ m N b M0 T E γ Z fIn W t) ≤
            ENNReal.ofReal (C * trkV4_ell N * ν ^ (-(1 / 6 : ℝ)))

/-- The projected drift change of tag `i` given the tagged inputs. -/
noncomputable def trkV4_projDrift (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) {n : ℕ} (b M0 T : ℝ)
    (ν : ℝ) (E : ℝ → Pos → Pos) (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) (X : Fin k → Pos) (i : Fin k) : Pos :=
  (∫ y, trkV4_Ka φ (trkV4_d N ν) (X i - y)
      ∂(trkV4_sigma φ m N b M0 T E Z fIn W t))
    - (trkV4_pR φ m N b M0 T E Z fIn W t) • E t (X i)
    + ((trkV4_pR φ m N b M0 T E Z fIn W t) / (N : ℝ)) •
        ∑ j ∈ Finset.univ.erase i, trkV4_Ka φ (trkV4_d N ν) (X i - X j)

/-- The sum of the tag-tag projected drift terms along tagged reference paths. -/
noncomputable def trkV4_tagTerm (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) {n : ℕ} (b M0 T : ℝ)
    (ν : ℝ) (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config n × Noise n → ℝ → Config n)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (t : ℝ)
    (ζ : Fin k → Phase × C(ℝ≥0, Pos)) : Pos :=
  ∑ i : Fin k, ((trkV4_pR φ m N b M0 T E Z fIn W t) / (N : ℝ)) •
    ∑ j ∈ Finset.univ.erase i,
      trkV4_Ka φ (trkV4_d N ν) ((γ (ζ i) t).1 - (γ (ζ j) t).1)

/-- **V4 target (projection onto the tags).** The first two terms of the projected
drift change have `L²` norm `O(ℓ ν^{-1/6})`, and Itô's isometry bounds the
tag-tag sum in `eq:tag` by
`C √(k/ν) (ℓ ν^{-1/6} + √(k/(N²d)) + k/N)`. -/
def trkV4Projection : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkV4_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 →
        ∀ (CS : ℝ), 0 ≤ CS → ∀ (C₀' : ℝ), 0 < C₀' → ∃ C : ℝ, 0 < C ∧
        ∀ (N k : ℕ), 2 ≤ N → 1 ≤ k → k ≤ N →
          ∀ (ν : ℝ), InRange L0 ν N → k * trkV4_gamma N ν ≤ 1 →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
          ∀ Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k),
            (∀ᵐ ω ∂(sampleLaw (N - k) fIn W), trkV4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
          (∀ t : ℝ, t ∈ Icc (0 : ℝ) T →
            trkV4_fieldL2 (fun x : Pos =>
              (∫ y, trkV4_Ka φ (trkV4_d N ν) (x - y)
                  ∂(trkV4_sigma φ m N b M0 T E Z fIn W t))
                - (trkV4_pR φ m N b M0 T E Z fIn W t) • E t x) ≤
              ENNReal.ofReal (C * trkV4_ell N * ν ^ (-(1 / 6 : ℝ)))) ∧
          (∀ t : ℝ, t ∈ Icc (0 : ℝ) T →
            (∫⁻ ζ : Fin k → Phase × C(ℝ≥0, Pos),
                ENNReal.ofReal (‖trkV4_tagTerm φ m N k b M0 T ν E γ Z fIn W t ζ‖ ^ 2)
                ∂(Measure.pi fun _ : Fin k => oneLaw fIn W)) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (C * Real.sqrt ((k : ℝ) / ν) *
                (trkV4_ell N * ν ^ (-(1 / 6 : ℝ)) +
                  Real.sqrt ((k : ℝ) / ((N : ℝ) ^ 2 * trkV4_d N ν)) +
                    (k : ℝ) / (N : ℝ))))

/-- The exported bundle of block V4: the frozen headline `TVClaim` (`T1`) together
with the first-marginal, `‖b_t‖₂`, and projection targets. -/
def trkV4All : Prop :=
  TVClaim ∧ trkV4FirstMarginal ∧ trkV4B2 ∧ trkV4Projection

end VPFPChaos.Tracking.Interface
