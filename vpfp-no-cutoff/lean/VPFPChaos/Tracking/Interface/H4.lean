module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import VPFPChaos.Infra.Dynkin.Taylor
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface H4: the `Y_k` inequality, comparison and `eq:joint`, `eq:exp`

Target of `harness/tracking/PLAN.md`, block H4 (`VPFP-tracking.tex`, L320-359).
Starting from H1--H3, the norms `Y_k = ‖e^{λ𝔥_k} h_k‖_{L^q(𝒲_k)}` satisfy the
integrated `Y_k^q` inequality displayed below (multiplied by `q Y_k^{q-1}`, with only
the last two source terms at `k = 0`), and comparison with `e^{k l + j}` gives
`Y_k ≤ e^{k l + j}` for solutions of the ODEs for `l, j` with `l(0) = log C`,
`j(0) = C N α²/a`.  Consequently we obtain `eq:exp`
`E[χ_t exp(± N a² R_t(y))] ≤ exp(C N a³ L)` and, by duality at `α = 0`, `eq:joint`
`E[χ_s Φ(Z_{1:k}(s))] ≤ C^k ‖Φ‖_{L^{q'}(w^{⊗k})}` for `Φ ≥ 0`, `1 ≤ k ≤ n`.

Main declarations: `trkH4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Dynkin

/-- `L = log(e+N)`. -/
noncomputable def trkH4_L (N : ℕ) : ℝ := Real.log (Real.exp 1 + (N : ℝ))

/-- `a = (L^2/N)^{1/3}`. -/
noncomputable def trkH4_a (N : ℕ) : ℝ := ((trkH4_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `B = a exp(b L^{1/3})`. -/
noncomputable def trkH4_B (b : ℝ) (N : ℕ) : ℝ :=
  trkH4_a N * Real.exp (b * (trkH4_L N) ^ (1 / 3 : ℝ))

/-- `J = 2 + 2/(m-3)`, which is strictly larger than `1 + 2/(m-3)`. -/
noncomputable def trkH4_J (m : ℝ) : ℝ := 2 + 2 / (m - 3)

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkH4_Mollifier (φ : Pos → ℝ) : Prop where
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
noncomputable def trkH4_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- `K * ψ` for a scalar density `ψ`. -/
noncomputable def trkH4_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- `φ_a * φ_a`. -/
noncomputable def trkH4_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkH4_phiA φ a (y - z) * trkH4_phiA φ a z

/-- `K_a = K * φ_a * φ_a`. -/
noncomputable def trkH4_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkH4_kernelConv (fun y => trkH4_phi2 φ a y) x

/-- `g(x) = |x|^{-1} - (|·|^{-1} * φ_a * φ_a)(x)`. -/
noncomputable def trkH4_g (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  ‖x‖⁻¹ - ∫ y, ‖x - y‖⁻¹ * trkH4_phi2 φ a y

/-- `A = K - K_a`; it equals `-∇g` by Newton's theorem. -/
noncomputable def trkH4_A (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  kC x - trkH4_Ka φ a x

/-- Force of an `n`-particle subsystem with factor `1/N`. -/
noncomputable def trkH4_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force. -/
structure trkH4_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkH4_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` in `[0,∞]`, equal to `⊤` at `x = 0`. -/
noncomputable def trkH4_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- Initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i-X_j|^{-1} ≤ M_0`. -/
noncomputable def trkH4_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkH4_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- `D_t = K_a * μ_t - E_t`, evaluated at `x`. -/
noncomputable def trkH4_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkH4_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkH4_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkH4_D φ a N E Z t (Z t i).1

/-- The non-initial stopping conditions of Section 2. -/
def trkH4_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkH4_B b N ≤ ‖trkH4_c φ (trkH4_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkH4_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: zero if the initial restriction fails, otherwise the first
time in `[0,T]` at which a stop condition holds, and `T+1` if none occurs. -/
noncomputable def trkH4_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkH4_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH4_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH4_bad φ m N b E Z t}
    else T + 1

/-- `χ_t = 1_{t < τ}`. -/
noncomputable def trkH4_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkH4_tau φ m N b M0 T E Z then 1 else 0

/-- The backward test `u(s) = P_{s,t} J_a` and `G = ∇_v u`: `u` solves the frozen
backward equation `∂_s u + v·∇_x u + E·∇_v u + ν Δ_v u = 0` on `[0,t]`. -/
structure trkH4_Backward (ν t : ℝ) (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ)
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
noncomputable def trkH4_weight (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) : ℝ :=
  trkH4_chi φ m N b M0 T E (Z ω) s *
    Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
        (u s (Z ω s j) - mfun t) else 0)
      - α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) r j) (Gfun r (Z ω r j)))

/-- The weighted marginal `h_k(s)` as a finite measure on `Fin k → Phase`: the
`sampleLaw`-pushforward of the first `k` phases under the exponential weight. -/
noncomputable def trkH4_hk (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) : Measure (Fin k → Phase) :=
  ((sampleLaw n fIn W).withDensity (fun ω =>
      ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))).map
    (fun ω (i : Fin k) => Z ω s (Fin.castLE hk i))

/-- `q = ⌈L⌉`. -/
noncomputable def trkH4_q (N : ℕ) : ℕ := Nat.ceil (trkH4_L N)

/-- `𝔥_k = ∑_{i≤k}|v_i|² + (2/N)∑_{i<j≤k} g(x_i-x_j)`. -/
noncomputable def trkH4_Hk (φ : Pos → ℝ) (N : ℕ) (k : ℕ) (z : Fin k → Phase) : ℝ :=
  ∑ i : Fin k, ‖(z i).2‖ ^ 2
    + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        if i < j then trkH4_g φ (trkH4_a N) ((z i).1 - (z j).1) else 0

/-- `𝒲_k = ∏_{i≤k}⟨x_i⟩^{m(q-1)}`. -/
noncomputable def trkH4_Wcal (m : ℝ) (q : ℕ) (k : ℕ) (z : Fin k → Phase) : ℝ :=
  ∏ i : Fin k, (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)

/-- The single-particle weight `w(x,v) = ⟨x⟩^{-m} e^{-λ_*|v|²}`. -/
noncomputable def trkH4_w (m lamStar : ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamStar * ‖z.2‖ ^ 2))

/-- The product weight `w^{⊗j}`. -/
noncomputable def trkH4_wtensor (m lamStar : ℝ) (j : ℕ) (y : Fin j → Phase) : ℝ :=
  ∏ i : Fin j, trkH4_w m lamStar (y i)

/-- The density `h_k(s)` of the weighted marginal with respect to Lebesgue measure. -/
noncomputable def trkH4_hdens (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (z : Fin k → Phase) : ℝ :=
  ENNReal.toReal ((trkH4_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s).rnDeriv volume z)

/-- `Y_k(s) = ‖e^{λ(s)𝔥_k} h_k(s)‖_{L^q(𝒲_k)}`. -/
noncomputable def trkH4_Y (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (∫ z, (Real.exp (lam s * trkH4_Hk φ N k z) *
      trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q
    * trkH4_Wcal m q k z) ^ (1 / (q : ℝ) : ℝ)

/-- `Y_j = 0` for `j > n`, as in the paper's convention. -/
noncomputable def trkH4_Yc (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (q : ℕ) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if h : k ≤ n then
    trkH4_Y φ m N b M0 T E k h q α u Gfun mfun fIn W Z lam t s
  else 0

/-- The law of the reference position at time `t`. -/
noncomputable def trkH4_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- One component of `(K * φ_a)(y - x)`, the function `J_a` of the backward test. -/
noncomputable def trkH4_Ja (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) : ℝ :=
  (trkH4_kernelConv (trkH4_phiA φ a) (y - x)) jc

/-- `m_t = ∫ J_a(y,x) ρ_t(dx)` for the component `jc`. -/
noncomputable def trkH4_m (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (t : ℝ) (y : Pos) (jc : Fin 3) : ℝ :=
  ∫ x, trkH4_Ja φ a y x jc ∂(trkH4_rho fIn W γ t)

/-- The backward-test remainder `R_t(y)` of `VPFP-tracking.tex` L225-226. -/
noncomputable def trkH4_R (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (_fIn : Phase → ℝ) (_W : Measure C(ℝ≥0, Pos))
    (_γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (mfun : ℝ → ℝ)
    (Gfun : ℝ → Phase → Pos) {n : ℕ} (Z : ℝ → Config n)
    (t : ℝ) (y : Pos) (jc : Fin 3) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin n,
    (trkH4_Ja φ a y (Z t i).1 jc - mfun t
      - ∫ s in (0 : ℝ)..t,
          inner ℝ (trkH4_c φ a N E Z s i) (Gfun s (Z s i)))

/-- `λ' = -64 λ²` on `[0,T]` with `λ > 0`. -/
def trkH4_lamODE (lam : ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) ∧
    ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt lam (-64 * (lam s) ^ 2) s

/-- The `L^{q'}(w^{⊗k})` norm of `Φ` used in `eq:joint`. -/
noncomputable def trkH4_Lqprime (m : ℝ) (q k : ℕ) (lamStar : ℝ)
    (Φ : (Fin k → Phase) → ℝ) : ℝ≥0∞ :=
  (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Φ z) ^ ((q : ℝ) / ((q : ℝ) - 1))) *
        ENNReal.ofReal (trkH4_wtensor m lamStar k z) ∂volume)
    ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)

/-- The left-hand side of `eq:joint`: `E[χ_s Φ(Z_{1:k}(s))]`. -/
noncomputable def trkH4_jointExp (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ)
    (Φ : (Fin k → Phase) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (trkH4_chi φ m N b M0 T E (Z ω) s *
      Φ (fun i : Fin k => Z ω s (Fin.castLE hk i))) ∂(sampleLaw n fIn W)

/-- The left-hand side of `eq:exp`: `E[χ_t exp(ε N a² R_t(y))]`. -/
noncomputable def trkH4_expLHS (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) {n : ℕ}
    (Z : Config n × Noise n → ℝ → Config n) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) (t : ℝ) (y : Pos) (jc : Fin 3) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (trkH4_chi φ m N b M0 T E (Z ω) t *
      Real.exp (ε * (N : ℝ) * (trkH4_a N) ^ 2 *
        trkH4_R φ (trkH4_a N) N E fIn W γ mfun Gfun (Z ω) t y jc))
    ∂(sampleLaw n fIn W)

/-- `U(s) = ‖G(s)‖_∞`, the uniform bound of the velocity gradient. -/
noncomputable def trkH4_U (Gfun : ℝ → Phase → Pos) (s : ℝ) : ℝ :=
  sSup (Set.range fun z : Phase => ‖Gfun s z‖)

/-- `g_j(s) = ‖ |G(s)|^j ‖_{L^{q'}(w)}`, with `w(x,v) = ⟨x⟩^{-m} e^{-λ_*|v|²}`. -/
noncomputable def trkH4_gj (m : ℝ) (q j : ℕ) (lamStar : ℝ)
    (Gfun : ℝ → Phase → Pos) (s : ℝ) : ℝ :=
  (∫ z : Phase,
      ‖Gfun s z‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) *
        trkH4_w m lamStar z)
    ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)

/-- The integrated `Y_k^q` inequality of H4, written after multiplication by
`q Y_k^{q-1}`; at `k = 0` only the last two source terms occur. -/
def trkH4_Yineq (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (ν : ℝ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (q : ℕ) (α C : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ t →
    let Yk : ℝ → ℝ := fun r =>
      trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t r
    let Yk1 : ℝ → ℝ := fun r =>
      trkH4_Yc φ m N b M0 T E (k + 1) q α u Gfun mfun fIn W Z lam t r
    let Yk2 : ℝ → ℝ := fun r =>
      trkH4_Yc φ m N b M0 T E (k + 2) q α u Gfun mfun fIn W Z lam t r
    Yk r ^ q - Yk s ^ q ≤
      ∫ v in s..r, (q : ℝ) * Yk v ^ (q - 1) *
        (if k = 0 then
           C * (N : ℝ) * |α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun v * Yk2 v
            + C * (N : ℝ) * ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun v * Yk1 v
         else
           C * (k : ℝ) * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν
              + |α| * trkH4_B b N * trkH4_U Gfun v) * Yk v
            + C * (k : ℝ) * ((q : ℝ) * (trkH4_a N) ^ 2 / ν) *
                (Yk1 v) ^ 2 / Yk v
            + C * (k : ℝ) * |α| * trkH4_a N * trkH4_U Gfun v * Yk1 v
            + C * (N : ℝ) * |α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun v * Yk2 v
            + C * (N : ℝ) * ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun v * Yk1 v)

/-- **Block H4** (TeX lines 320--359): the `Y_k` inequality, comparison with
`e^{kl+j}`, and the conclusions `eq:exp` and `eq:joint`. -/
def trkH4All : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH4_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (b : ℝ), 0 < b →
  ∀ (L0 : ℝ), 2 * b + 1 < L0 →
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
    IsData T C0 m κ ν fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), 4 ≤ q → q = trkH4_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T →
  lam 0 < min (κ / 2) (1 / 2) →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
    trkH4_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
    -- the integrated Y_k inequality
    trkH4_Yineq φ m N ν b M0 T E k hk q α C u Gfun mfun fIn W Z lam t ∧
    -- comparison with e^{k l + j}
    ((∀ (k' : ℕ) (hk' : k' ≤ n),
        trkH4_Yineq φ m N ν b M0 T E k' hk' q α C u Gfun mfun fIn W Z lam t) →
      (∀ (k' : ℕ) (hk' : k' ≤ n),
        trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k' * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N)) →
      ∀ (C1 C2 : ℝ),
        3 * C < C1 →
        C * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν) < C1 →
        3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) < C2 →
        ∀ (l j : ℝ → ℝ),
          l 0 = Real.log C →
          j 0 = C * (N : ℝ) * α ^ 2 / trkH4_a N →
          (∀ r ∈ Icc (0 : ℝ) T,
            HasDerivAt l (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) *
              trkH4_U Gfun r) r ∧
            HasDerivAt j (C2 * (N : ℝ) *
              (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
                ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r) →
          ∀ (k' : ℕ) (hk' : k' ≤ n), ∀ r ∈ Icc (0 : ℝ) t,
            trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t r ≤
              Real.exp ((k' : ℝ) * l r + j r)) ∧
    -- eq:exp
    (∀ (y : Pos) (jc : Fin 3) (mfunY : ℝ → ℝ)
      (uY : ℝ → Phase → ℝ) (GfunY : ℝ → Phase → Pos),
      trkH4_Backward ν t E uY GfunY →
      (∀ z : Phase, uY t z = trkH4_Ja φ (trkH4_a N) y z.1 jc) →
      (∀ r ∈ Icc (0 : ℝ) T, mfunY r = trkH4_m φ (trkH4_a N) fIn W γ r y jc) →
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        trkH4_expLHS φ m N b M0 T E fIn W γ Z GfunY mfunY t y jc ε ≤
          ENNReal.ofReal (Real.exp (C * (N : ℝ) * (trkH4_a N) ^ 3 * trkH4_L N))) ∧
    -- eq:joint
    (∀ s ∈ Icc (0 : ℝ) T, ∀ (k' : ℕ) (hk' : k' ≤ n), 1 ≤ k' →
      ∀ (Φ : (Fin k' → Phase) → ℝ), (∀ z, 0 ≤ Φ z) →
        trkH4_jointExp φ m N b M0 T E fIn W k' hk' Z s Φ ≤
          ENNReal.ofReal (C ^ k') * trkH4_Lqprime m q k' (lam T) Φ)

end VPFPChaos.Tracking.Interface
