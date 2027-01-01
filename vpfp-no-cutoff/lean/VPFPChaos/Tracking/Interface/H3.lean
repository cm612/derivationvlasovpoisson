module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import VPFPChaos.Infra.Dynkin.Taylor
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface H3: initial bound and projection estimates for `Y_k`

Target of `harness/tracking/PLAN.md`, block H3 (`VPFP-tracking.tex`, L305-319).
With the stopped weighted marginals `h_k` of H2, `𝔥_k = ∑_{i≤k}|v_i|² +
(2/N)∑_{i<j≤k} g(x_i-x_j)`, `𝒲_k = ∏_{i≤k}⟨x_i⟩^{m(q-1)}` and
`Y_k = ‖e^{λ𝔥_k} h_k‖_{L^q(𝒲_k)}`, the initial norm satisfies
`Y_k(0) ≤ C^k exp(CNα²/a)`.  Projecting out one or two further variables costs at
most `C Y_{k+j}` times the `L^{q'}(w^{⊗j})` norm of the integrand, uniformly in the
retained phases; the one-variable `L^{q'}` norm of `A` is at most
`C a^{1-3/q} ≲ a`, and the exponentially weighted flux obeys
`‖e^{λ𝔥_k} J_i‖_{L^q(𝒲_k)} ≤ B Y_k + C a Y_{k+1}`.

Main declarations: `trkH3All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Dynkin

/-- `L = log(e+N)`. -/
noncomputable def trkH3_L (N : ℕ) : ℝ := Real.log (Real.exp 1 + (N : ℝ))

/-- `a = (L^2/N)^{1/3}`. -/
noncomputable def trkH3_a (N : ℕ) : ℝ := ((trkH3_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `B = a exp(b L^{1/3})`. -/
noncomputable def trkH3_B (b : ℝ) (N : ℕ) : ℝ :=
  trkH3_a N * Real.exp (b * (trkH3_L N) ^ (1 / 3 : ℝ))

/-- `J = 2 + 2/(m-3)`, which is strictly larger than `1 + 2/(m-3)`. -/
noncomputable def trkH3_J (m : ℝ) : ℝ := 2 + 2 / (m - 3)

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkH3_Mollifier (φ : Pos → ℝ) : Prop where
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

/-- `φ_a = a^{-3} φ(·/a)`. -/
noncomputable def trkH3_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- `K * ψ` for a scalar density `ψ`. -/
noncomputable def trkH3_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- `φ_a * φ_a`. -/
noncomputable def trkH3_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkH3_phiA φ a (y - z) * trkH3_phiA φ a z

/-- `K_a = K * φ_a * φ_a`. -/
noncomputable def trkH3_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkH3_kernelConv (fun y => trkH3_phi2 φ a y) x

/-- `g(x) = |x|^{-1} - (|·|^{-1} * φ_a * φ_a)(x)`. -/
noncomputable def trkH3_g (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  ‖x‖⁻¹ - ∫ y, ‖x - y‖⁻¹ * trkH3_phi2 φ a y

/-- `A = K - K_a`; it equals `-∇g` by Newton's theorem. -/
noncomputable def trkH3_A (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  kC x - trkH3_Ka φ a x

/-- Force of an `n`-particle subsystem with factor `1/N`. -/
noncomputable def trkH3_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force. -/
structure trkH3_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkH3_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` in `[0,∞]`, equal to `⊤` at `x = 0`. -/
noncomputable def trkH3_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- Initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i-X_j|^{-1} ≤ M_0`. -/
noncomputable def trkH3_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkH3_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- `D_t = K_a * μ_t - E_t`, evaluated at `x`. -/
noncomputable def trkH3_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkH3_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkH3_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkH3_D φ a N E Z t (Z t i).1

/-- The law of the reference position at time `t`. -/
noncomputable def trkH3_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- One component of `(K * φ_a)(y - x)`, the function `J_a` of the backward test. -/
noncomputable def trkH3_Ja (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) : ℝ :=
  (trkH3_kernelConv (trkH3_phiA φ a) (y - x)) jc

/-- `m_t = ∫ J_a(y,x) ρ_t(dx)` for the component `jc`. -/
noncomputable def trkH3_m (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (t : ℝ) (y : Pos) (jc : Fin 3) : ℝ :=
  ∫ x, trkH3_Ja φ a y x jc ∂(trkH3_rho fIn W γ t)

/-- The non-initial stopping conditions of Section 2. -/
def trkH3_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkH3_B b N ≤ ‖trkH3_c φ (trkH3_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkH3_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: zero if the initial restriction fails, otherwise the first
time in `[0,T]` at which a stop condition holds, and `T+1` if none occurs. -/
noncomputable def trkH3_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkH3_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t}
    else T + 1

/-- `χ_t = 1_{t < τ}`. -/
noncomputable def trkH3_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkH3_tau φ m N b M0 T E Z then 1 else 0

/-- The backward test `u(s) = P_{s,t} J_a` and `G = ∇_v u`: `u` solves the frozen
backward equation `∂_s u + v·∇_x u + E·∇_v u + ν Δ_v u = 0` on `[0,t]`. -/
structure trkH3_Backward (ν t : ℝ) (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) : Prop where
  /-- Joint `C²` regularity in time and phase. -/
  contDiff : ContDiff ℝ 2 (fun p : ℝ × Phase => u p.1 p.2)
  /-- The backward equation. -/
  pde : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
    fderiv ℝ (fun r : ℝ => u r z) s 1
      + inner ℝ z.2 (gradient (fun x => u s (x, z.2)) z.1)
      + inner ℝ (E s z.1) (gradient (fun v => u s (z.1, v)) z.2)
      + ν * Laplacian.laplacian (fun v => u s (z.1, v)) z.2 = 0
  /-- `G` is the velocity gradient of `u`. -/
  grad_eq : ∀ s z, Gfun s z = gradient (fun v => u s (z.1, v)) z.2

/-- The exponential weight of the `k`-th marginal at time `s` and fixed horizon `t`:
`χ_s exp(α ∑_{j>k}(u(s,Z_j)-m_t) - α ∫_0^s ∑_j c_j · G(r,Z_j) dr)`. -/
noncomputable def trkH3_weight (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) : ℝ :=
  trkH3_chi φ m N b M0 T E (Z ω) s *
    Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
        (u s (Z ω s j) - mfun t) else 0)
      - α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j)))

/-- The weighted marginal `h_k(s)` as a finite measure on `Fin k → Phase`: the
`sampleLaw`-pushforward of the first `k` phases under the exponential weight. -/
noncomputable def trkH3_hk (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) : Measure (Fin k → Phase) :=
  ((sampleLaw n fIn W).withDensity (fun ω =>
      ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))).map
    (fun ω (i : Fin k) => Z ω s (Fin.castLE hk i))

/-- The drift of the `k`-particle forward equation: field `E` plus the retained
internal force `N^{-1} ∑_{j≤k, j≠i} A(x_i-x_j)`. -/
noncomputable def trkH3_drift (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (k : ℕ) (t : ℝ) (z : Fin k → Phase) : Fin k → Pos :=
  fun i => E t (z i).1
    + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, trkH3_A φ a ((z i).1 - (z j).1)

/-- Flux pairing: projection of `c_i + N^{-1}∑_{j>k} A_ij` against `∇_{v_i}ψ`. -/
noncomputable def trkH3_fluxPair (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ψ : (Fin k → Phase) → ℝ) : ℝ :=
  ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
    (∑ i : Fin k, inner ℝ
      (trkH3_c φ (trkH3_a N) N E (Z ω) s (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH3_A φ (trkH3_a N)
              ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
      (gradient (fun v => ψ (Function.update
        (fun l : Fin k => Z ω s (Fin.castLE hk l)) i
        (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).1, v)))
        ((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).2))
    ∂(sampleLaw n fIn W)

/-- `q = ⌈L⌉`. -/
noncomputable def trkH3_q (N : ℕ) : ℕ := Nat.ceil (trkH3_L N)

/-- `𝔥_k = ∑_{i≤k}|v_i|² + (2/N)∑_{i<j≤k} g(x_i-x_j)`. -/
noncomputable def trkH3_Hk (φ : Pos → ℝ) (N : ℕ) (k : ℕ) (z : Fin k → Phase) : ℝ :=
  ∑ i : Fin k, ‖(z i).2‖ ^ 2
    + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0

/-- `𝒲_k = ∏_{i≤k}⟨x_i⟩^{m(q-1)}`. -/
noncomputable def trkH3_Wcal (m : ℝ) (q : ℕ) (k : ℕ) (z : Fin k → Phase) : ℝ :=
  ∏ i : Fin k, (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)

/-- The single-particle weight `w(x,v) = ⟨x⟩^{-m} e^{-λ_*|v|²}`. -/
noncomputable def trkH3_w (m lamStar : ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamStar * ‖z.2‖ ^ 2))

/-- The product weight `w^{⊗j}`. -/
noncomputable def trkH3_wtensor (m lamStar : ℝ) (j : ℕ) (y : Fin j → Phase) : ℝ :=
  ∏ i : Fin j, trkH3_w m lamStar (y i)

/-- The density `h_k(s)` of the weighted marginal with respect to Lebesgue measure. -/
noncomputable def trkH3_hdens (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (z : Fin k → Phase) : ℝ :=
  ENNReal.toReal ((trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s).rnDeriv volume z)

/-- `Y_k(s) = ‖e^{λ(s)𝔥_k} h_k(s)‖_{L^q(𝒲_k)}`. -/
noncomputable def trkH3_Y (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (∫ z, (Real.exp (lam s * trkH3_Hk φ N k z) *
      trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q
    * trkH3_Wcal m q k z) ^ (1 / (q : ℝ) : ℝ)

/-- The flux representation: `J_i` is the projection of
`c_i + N^{-1}∑_{j>k} A_ij` on the retained `k` particles, tested against velocity
gradients. -/
def trkH3_Jrepr (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) t, ∀ ψ : (Fin k → Phase) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∫ z, ∑ i : Fin k, inner ℝ (J s i z)
        (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2))
      = trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ

/-- The `L^q(𝒲_k)` norm of `e^{λ𝔥_k} J_i` at time `s`. -/
noncomputable def trkH3_fluxNorm (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (q : ℕ)
    (lam : ℝ → ℝ) (s : ℝ) (k : ℕ) (J : (Fin k → Phase) → Pos) : ℝ :=
  (∫ z, (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q
      * trkH3_Wcal m q k z) ^ (1 / (q : ℝ) : ℝ)

/-- The one-variable `L^{q'}` norm of `A = K - K_a`. -/
noncomputable def trkH3_A_norm (φ : Pos → ℝ) (N : ℕ) (q : ℕ) : ℝ≥0∞ :=
  (∫⁻ y : Pos,
      ENNReal.ofReal (‖trkH3_A φ (trkH3_a N) y‖ ^ ((q : ℝ) / ((q : ℝ) - 1)))
      ∂volume) ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)

/-- Projection of `j = 1` or `2` further variables: the projected weighted marginal is
bounded by `C Y_{k+j}` times the `L^{q'}(w^{⊗j})` norm of the integrand, uniformly in
the retained phases. -/
def trkH3_projection (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s C : ℝ)
    (j : ℕ) (hkj : k + j ≤ n)
    (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ) : Prop :=
  (∀ z y, 0 ≤ Φ z y) →
  Measurable (Function.uncurry Φ) →
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
              trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
                (Fin.append z y) * Φ z y) ∂volume) ^ q
          * ENNReal.ofReal (trkH3_Wcal m q k z)) ^ (1 / (q : ℝ) : ℝ)
      ≤ ENNReal.ofReal (C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
            fIn W Z lam t s)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  trkH3_wtensor m (lam T) j y) ∂volume)
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ))

/-- **Block H3** (TeX lines 305--319): the initial bound for `Y_k`, the projection of
one or two further variables, the one-variable norm bound for `A`, and the weighted
flux norm bound. -/
def trkH3All : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (b : ℝ), 0 < b →
  ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
    IsData T C0 m κ ν fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH3_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T →
  lam 0 < min (κ / 2) (1 / 2) →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
    trkH3_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) →
    -- initial bound
    (trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N)) ∧
    -- projection of one or two variables
    (∀ s ∈ Icc (0 : ℝ) t, ∀ (j : ℕ), (j = 1 ∨ j = 2) → ∀ (hkj : k + j ≤ n)
        (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ),
      trkH3_projection φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ) ∧
    -- existence of a canonical weighted flux representative and its norm bound
    (∃ (J : ℝ → Fin k → (Fin k → Phase) → Pos),
      trkH3_Jrepr φ m N b M0 T E k hk α u Gfun mfun fIn W Z t J ∧
      ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin k,
        trkH3_fluxNorm φ m N q lam s k (fun z => J s i z)
          ≤ trkH3_B b N * trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s
            + C * trkH3_a N *
                (if hk1 : k + 1 ≤ n then
                  trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
                else 0)) ∧
    -- one-variable norm of A
    (trkH3_A_norm φ N q ≤
        ENNReal.ofReal (C * (trkH3_a N) ^ (1 - 3 / (q : ℝ))) ∧
      (trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤ C * trkH3_a N)

end VPFPChaos.Tracking.Interface
