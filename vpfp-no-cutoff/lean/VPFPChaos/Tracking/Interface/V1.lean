module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.RefData
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface V1: shell estimate and change-of-measure cost

This file states the two targets of block V1 of `VPFP-tracking.tex`
(L440--494): the shell estimate `eq:shell` and the change-of-measure cost
estimate `eq:cost`.  All auxiliary objects are those of the paper (`L`, `a`, `B`,
the mollified kernel `K_a`, the stopped `n`-particle system with factor `1/N`,
the stopping time `τ`, and the comparison law `Q` of a bath of `N-k` particles and
`k` independent reference tags).

The file only defines the two target propositions and the exported bundle
`trkV1All`; there are no proofs.

Main declarations: `trkV1Shell`, `trkV1Cost`, `trkV1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `L(N) = log(e + N)`. -/
noncomputable def trkV1_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- `ℓ = N^{-1/3}`. -/
noncomputable def trkV1_ell (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- `a = (L²/N)^{1/3}`. -/
noncomputable def trkV1_a (N : ℕ) : ℝ :=
  ((trkV1_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `B = a exp(b L^{1/3})`. -/
noncomputable def trkV1_B (b : ℝ) (N : ℕ) : ℝ :=
  trkV1_a N * Real.exp (b * (trkV1_L N) ^ (1 / 3 : ℝ))

/-- The fixed spatial exponent `J = 2 + 2/(m-3)`, which satisfies `J > 1 + 2/(m-3)`. -/
noncomputable def trkV1_J (m : ℝ) : ℝ :=
  2 + 2 / (m - 3)

/-- `γ = (N ν²)^{-1/3}`. -/
noncomputable def trkV1_gamma (N : ℕ) (ν : ℝ) : ℝ :=
  ((N : ℝ) * ν ^ 2) ^ (-(1 / 3 : ℝ))

/-- `d = (N² ν)^{-1/3}`. -/
noncomputable def trkV1_d (N : ℕ) (ν : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * ν) ^ (-(1 / 3 : ℝ))

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkV1_Mollifier (φ : Pos → ℝ) : Prop where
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
noncomputable def trkV1_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * ψ`. -/
noncomputable def trkV1_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- The scalar convolution `φ_a * φ_a`. -/
noncomputable def trkV1_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkV1_phiA φ a (y - z) * trkV1_phiA φ a z

/-- The mollified kernel `K_a = K * φ_a * φ_a`. -/
noncomputable def trkV1_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkV1_kernelConv (fun y => trkV1_phi2 φ a y) x

/-- The `N`-scaled force of an `n`-particle subsystem: `(1/N) ∑_{j ≠ i} K(X_i - X_j)`. -/
noncomputable def trkV1_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force. -/
structure trkV1_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkV1_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` as an extended nonnegative number, `⊤` at `x = 0`. -/
noncomputable def trkV1_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- The initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i - X_j|^{-1} ≤ M_0`. -/
noncomputable def trkV1_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkV1_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- The regular part `D_t = K_a * μ_t - E_t` of the force. -/
noncomputable def trkV1_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkV1_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkV1_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkV1_D φ a N E Z t (Z t i).1

/-- The stopping conditions other than the initial restriction. -/
def trkV1_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkV1_B b N ≤ ‖trkV1_c φ (trkV1_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkV1_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: `0` if the initial restriction fails, otherwise the first time in
`[0,T]` where a stop condition holds, and `T+1` if no stop occurs on `[0,T]`. -/
noncomputable def trkV1_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkV1_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkV1_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkV1_bad φ m N b E Z t}
    else T + 1

/-- The indicator `χ_t = 1_{t < τ}`. -/
noncomputable def trkV1_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkV1_tau φ m N b M0 T E Z then 1 else 0

/-- The shell function `L_h(x) = N^{-1} ∑_{h ≤ |x - X_j| < 2h} |x - X_j|^{-2}`. -/
noncomputable def trkV1_Lh (N : ℕ) {n : ℕ} (z : Config n) (h : ℝ) (x : Pos) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ j : Fin n,
    if h ≤ ‖x - (z j).1‖ ∧ ‖x - (z j).1‖ < 2 * h then
      ENNReal.ofReal ((‖x - (z j).1‖ ^ 2)⁻¹)
    else 0

/-- The spatial reference measure `ρ_t` of the law of `(γ t).1`. -/
noncomputable def trkV1_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- **V1 target (`eq:shell`).** For `N^{-4}/2 ≤ h ≤ a`, at a fixed time `t ∈ [0,T]`,
with `x` prescribed or equal to `X_i`, the stopped `n`-particle system satisfies
`P(t < τ, L_h > 0) ≲ N h³` and `E[χ_t L_h²] ≲ (N h)^{-1} + h²`. -/
def trkV1Shell : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkV1_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (C₀' : ℝ), 0 < C₀' →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
        ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
        ∀ Z : Config n × Noise n → ℝ → Config n,
          (∀ᵐ ω ∂(sampleLaw n fIn W), trkV1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
        ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
        ∀ (h : ℝ), (N : ℝ) ^ (-4 : ℝ) / 2 ≤ h → h ≤ trkV1_a N →
          (∀ x : Pos,
            (sampleLaw n fIn W) {ω | t < trkV1_tau φ m N b M0 T E (Z ω) ∧
                0 < trkV1_Lh N (Z ω t) h x} ≤ ENNReal.ofReal (C * (N : ℝ) * h ^ 3) ∧
            ∫⁻ ω, (ENNReal.ofReal (trkV1_chi φ m N b M0 T E (Z ω) t)
                * trkV1_Lh N (Z ω t) h x) ^ (2 : ℕ) ∂(sampleLaw n fIn W) ≤
              ENNReal.ofReal (C * (((N : ℝ) * h)⁻¹ + h ^ 2))) ∧
          (∀ i : Fin n,
            (sampleLaw n fIn W) {ω | t < trkV1_tau φ m N b M0 T E (Z ω) ∧
                0 < trkV1_Lh N (Z ω t) h (Z ω t i).1} ≤ ENNReal.ofReal (C * (N : ℝ) * h ^ 3) ∧
            ∫⁻ ω, (ENNReal.ofReal (trkV1_chi φ m N b M0 T E (Z ω) t)
                * trkV1_Lh N (Z ω t) h (Z ω t i).1) ^ (2 : ℕ) ∂(sampleLaw n fIn W) ≤
              ENNReal.ofReal (C * (((N : ℝ) * h)⁻¹ + h ^ 2)))

/-- The product space of the comparison law `Q`: a bath of `N-k` particles and `k`
independent reference tags. -/
abbrev trkV1_CostSpace (N k : ℕ) :=
  (Config (N - k) × Noise (N - k)) × (Fin k → Phase × C(ℝ≥0, Pos))

/-- The comparison law `Q = sampleLaw(N-k, fIn, W) ⊗ (oneLaw(fIn, W))^{⊗k}`. -/
noncomputable def trkV1_Q (N k : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) :
    Measure (trkV1_CostSpace N k) :=
  (sampleLaw (N - k) fIn W).prod (Measure.pi fun _ : Fin k => oneLaw fIn W)

/-- The drift change divided by `√(2ν)` of the tag `i`, set to zero after the stop:
the new tag drift is the sum of `K_d/N` over all bath particles and all other tags,
replacing the reference drift `E_t`. -/
noncomputable def trkV1_delta (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) (b M0 T ν : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k))
    (i : Fin k) (ω : trkV1_CostSpace N k) (t : ℝ) : Pos :=
  if t < trkV1_tau φ m N b M0 T E (Z ω.1) then
    (Real.sqrt (2 * ν))⁻¹ •
      ((N : ℝ)⁻¹ • ((∑ j : Fin (N - k),
            trkV1_Ka φ (trkV1_d N ν) ((γ (ω.2 i) t).1 - (Z ω.1 t j).1))
          + ∑ j : Fin k, if j = i then (0 : Pos) else
            trkV1_Ka φ (trkV1_d N ν) ((γ (ω.2 i) t).1 - (γ (ω.2 j) t).1))
        - E t (γ (ω.2 i) t).1)
  else 0

/-- The drift change divided by `√(2ν)` of the bath particle `j`, set to zero after the
stop: the bath particles acquire the forces `K_d/N` of all tagged particles. -/
noncomputable def trkV1_deltaBath (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) (b M0 T ν : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k))
    (j : Fin (N - k)) (ω : trkV1_CostSpace N k) (t : ℝ) : Pos :=
  if t < trkV1_tau φ m N b M0 T E (Z ω.1) then
    (Real.sqrt (2 * ν))⁻¹ •
      ((N : ℝ)⁻¹ • ∑ i : Fin k,
        trkV1_Ka φ (trkV1_d N ν) ((Z ω.1 t j).1 - (γ (ω.2 i) t).1))
  else 0

/-- The integrated squared drift change
`U = ∑_{j=1}^{N-k} ∫_0^T |δ_j^{m bath}|² dt + ∑_{i=1}^k ∫_0^T |δ_i|² dt`
over all `N` particles, set to zero after the stop. -/
noncomputable def trkV1_U (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) (b M0 T ν : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k))
    (ω : trkV1_CostSpace N k) : ℝ≥0∞ :=
  (∑ j : Fin (N - k), ∫⁻ t in Icc (0 : ℝ) T,
      ENNReal.ofReal (‖trkV1_deltaBath φ m N k b M0 T ν E γ Z j ω t‖ ^ 2) ∂volume)
    + ∑ i : Fin k, ∫⁻ t in Icc (0 : ℝ) T,
      ENNReal.ofReal (‖trkV1_delta φ m N k b M0 T ν E γ Z i ω t‖ ^ 2) ∂volume

/-- The event `𝒜`: `τ ≤ T`, or a pair involving a tag reaches distance `≤ d` by `T ∧ τ`. -/
def trkV1_Aevent (φ : Pos → ℝ) (m : ℝ) (N k : ℕ) (b M0 T ν : ℝ)
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k))
    (ω : trkV1_CostSpace N k) : Prop :=
  trkV1_tau φ m N b M0 T E (Z ω.1) ≤ T ∨
    ∃ t ∈ Icc (0 : ℝ) T, ∃ i : Fin k,
      t ≤ trkV1_tau φ m N b M0 T E (Z ω.1) ∧
        ((∃ j : Fin (N - k),
            ‖(γ (ω.2 i) t).1 - (Z ω.1 t j).1‖ ≤ trkV1_d N ν) ∨
          (∃ j : Fin k, j ≠ i ∧
            ‖(γ (ω.2 i) t).1 - (γ (ω.2 j) t).1‖ ≤ trkV1_d N ν))

/-- **V1 target (`eq:cost`).** `Q(𝒜) + E_Q U ≲ k γ` with
`γ = (N ν²)^{-1/3}` and `d = (N² ν)^{-1/3}`. -/
def trkV1Cost : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkV1_Mollifier φ → ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 →
        ∀ (CS : ℝ), 0 ≤ CS → ∀ (C₀' : ℝ), 0 < C₀' → ∃ C : ℝ, 0 < C ∧
        ∀ (N k : ℕ), 2 ≤ N → 1 ≤ k → k ≤ N →
          ∀ (ν : ℝ), InRange L0 ν N → k * trkV1_gamma N ν ≤ 1 →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
            (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
              ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
          ∀ Z : Config (N - k) × Noise (N - k) → ℝ → Config (N - k),
            (∀ᵐ ω ∂(sampleLaw (N - k) fIn W),
              trkV1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
            (trkV1_Q N k fIn W) {ω | trkV1_Aevent φ m N k b M0 T ν E γ Z ω}
              + ∫⁻ ω, trkV1_U φ m N k b M0 T ν E γ Z ω ∂(trkV1_Q N k fIn W)
              ≤ ENNReal.ofReal (C * (k : ℝ) * trkV1_gamma N ν)

/-- The exported bundle of block V1: shell estimate and cost estimate. -/
def trkV1All : Prop := trkV1Shell ∧ trkV1Cost

end VPFPChaos.Tracking.Interface
