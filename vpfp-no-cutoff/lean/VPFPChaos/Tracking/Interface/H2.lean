module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import VPFPChaos.Infra.Dynkin.Taylor

/-!
# Interface H2: forward inequality for the exponentially weighted marginals `h_k`

Target of `harness/tracking/PLAN.md`, block H2 (`VPFP-tracking.tex`, L271-295).
For the stopped `n`-particle subsystem with the factor `1/N` kept in the force and
`N - N^(1/3) ≤ n ≤ N`, let `h_k` be the law of the first `k` phases weighted by
`χ_s exp(α ∑_{j>k}(u(s,Z_j) - m_t) - α ∫_0^s ∑_j c_j · G(r,Z_j) dr)`.
The forward equation for `h_k` has field `E`, internal forces `A_ij/N` among the retained
labels and diffusion `ν`; its velocity flux projects `c_i + N^{-1}∑_{j>k} A_ij`, its
scalar source is the projection of the three displayed terms below, and killing gives a
non-positive measure.  As only the absolute value of the three source terms is used later,
we state the resulting weak inequality with the absolute-source pairing.

Main declarations: `trkH2All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Dynkin

/-- `L = log(e+N)`. -/
noncomputable def trkH2_L (N : ℕ) : ℝ := Real.log (Real.exp 1 + (N : ℝ))

/-- `a = (L^2/N)^{1/3}`. -/
noncomputable def trkH2_a (N : ℕ) : ℝ := ((trkH2_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `B = a exp(b L^{1/3})`. -/
noncomputable def trkH2_B (b : ℝ) (N : ℕ) : ℝ :=
  trkH2_a N * Real.exp (b * (trkH2_L N) ^ (1 / 3 : ℝ))

/-- `J = 2 + 2/(m-3)`, which is strictly larger than `1 + 2/(m-3)`. -/
noncomputable def trkH2_J (m : ℝ) : ℝ := 2 + 2 / (m - 3)

/-- A smooth radial probability density supported in `B_{1/2}`. -/
structure trkH2_Mollifier (φ : Pos → ℝ) : Prop where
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
noncomputable def trkH2_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- `K * ψ` for a scalar density `ψ`. -/
noncomputable def trkH2_kernelConv (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, (ψ y) • kC (x - y)

/-- `φ_a * φ_a`. -/
noncomputable def trkH2_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkH2_phiA φ a (y - z) * trkH2_phiA φ a z

/-- `K_a = K * φ_a * φ_a`. -/
noncomputable def trkH2_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkH2_kernelConv (fun y => trkH2_phi2 φ a y) x

/-- `g(x) = |x|^{-1} - (|·|^{-1} * φ_a * φ_a)(x)`. -/
noncomputable def trkH2_g (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  ‖x‖⁻¹ - ∫ y, ‖x - y‖⁻¹ * trkH2_phi2 φ a y

/-- `A = K - K_a`; it equals `-∇g` by Newton's theorem. -/
noncomputable def trkH2_A (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  kC x - trkH2_Ka φ a x

/-- Force of an `n`-particle subsystem with factor `1/N`. -/
noncomputable def trkH2_forceN (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- `eq:sde` for an `n`-particle subsystem with the factor `1/N` kept in the force. -/
structure trkH2_IsSolN (N : ℕ) (ν : ℝ) {n : ℕ} (T : ℝ) (z0 : Config n)
    (w : Fin n → C(ℝ≥0, Pos)) (Z : ℝ → Config n) : Prop where
  /-- Continuity of the path on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Icc 0 T)
  /-- No collision on `[0,T]`. -/
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  /-- Position integral equation. -/
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- Velocity integral equation. -/
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2
    + (∫ s in (0 : ℝ)..t, trkH2_forceN N (Z s) i) + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- `|x|^{-1}` in `[0,∞]`, equal to `⊤` at `x = 0`. -/
noncomputable def trkH2_invLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- Initial inverse-distance restriction `max_i N^{-1} ∑_{j ≠ i} |X_i-X_j|^{-1} ≤ M_0`. -/
noncomputable def trkH2_initOK (N : ℕ) (M0 : ℝ) {n : ℕ} (X : Fin n → Pos) : Prop :=
  ∀ i : Fin n, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, trkH2_invLen (X i - X j)
    ≤ ENNReal.ofReal M0

/-- `D_t = K_a * μ_t - E_t`, evaluated at `x`. -/
noncomputable def trkH2_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkH2_Ka φ a (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkH2_c (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (i : Fin n) : Pos :=
  trkH2_D φ a N E Z t (Z t i).1

/-- The non-initial stopping conditions of Section 2. -/
def trkH2_bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  (∃ i : Fin n, trkH2_B b N ≤ ‖trkH2_c φ (trkH2_a N) N E Z t i‖)
    ∨ (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin n, (N : ℝ) ^ (trkH2_J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: zero if the initial restriction fails, otherwise the first
time in `[0,T]` at which a stop condition holds, and `T+1` if none occurs. -/
noncomputable def trkH2_tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) : ℝ := by
  classical
  exact if ¬ trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH2_bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH2_bad φ m N b E Z t}
    else T + 1

/-- `χ_t = 1_{t < τ}`. -/
noncomputable def trkH2_chi (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : ℝ :=
  if t < trkH2_tau φ m N b M0 T E Z then 1 else 0

/-- The backward test `u(s) = P_{s,t} J_a` and `G = ∇_v u`: `u` solves the frozen
backward equation `∂_s u + v·∇_x u + E·∇_v u + ν Δ_v u = 0` on `[0,t]`. -/
structure trkH2_Backward (ν t : ℝ) (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ)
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
noncomputable def trkH2_weight (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) : ℝ :=
  trkH2_chi φ m N b M0 T E (Z ω) s *
    Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
        (u s (Z ω s j) - mfun t) else 0)
      - α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j) (Gfun r (Z ω r j)))

/-- The weighted marginal `h_k(s)` as a finite measure on `Fin k → Phase`: the
`sampleLaw`-pushforward of the first `k` phases under the exponential weight. -/
noncomputable def trkH2_hk (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) : Measure (Fin k → Phase) :=
  ((sampleLaw n fIn W).withDensity (fun ω =>
      ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))).map
    (fun ω (i : Fin k) => Z ω s (Fin.castLE hk i))

/-- The drift of the `k`-particle forward equation: field `E` plus the retained
internal force `N^{-1} ∑_{j≤k, j≠i} A(x_i-x_j)`. -/
noncomputable def trkH2_drift (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (k : ℕ) (t : ℝ) (z : Fin k → Phase) : Fin k → Pos :=
  fun i => E t (z i).1
    + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, trkH2_A φ a ((z i).1 - (z j).1)

/-- Flux pairing: projection of `c_i + N^{-1}∑_{j>k} A_ij` against `∇_{v_i}ψ`. -/
noncomputable def trkH2_fluxPair (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ψ : (Fin k → Phase) → ℝ) : ℝ :=
  ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
    (∑ i : Fin k, inner ℝ
      (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N)
              ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
      (gradient (fun v => ψ (Function.update
        (fun l : Fin k => Z ω s (Fin.castLE hk l)) i
        (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).1, v)))
        ((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).2))
    ∂(sampleLaw n fIn W)

/-- The scalar source of the forward equation of `h_k`: the three projected terms
`-α∑_{i≤k} c_i·G_i + (α/N)∑_{j>k}∑_{i≠j} A_{ji}·G_j + ν α²∑_{j>k}|G_j|²`. -/
noncomputable def trkH2_source (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (_u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ)
    (ω : Config n × Noise n) : ℝ :=
  -α * ∑ i : Fin k,
      inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i))
        (Gfun s (Z ω s (Fin.castLE hk i)))
    + (α / (N : ℝ)) * ∑ j : Fin n,
        if k ≤ (j : ℕ) then
          ∑ i : Fin n,
            if i ≠ j then
              inner ℝ (trkH2_A φ (trkH2_a N) ((Z ω s j).1 - (Z ω s i).1))
                (Gfun s (Z ω s j))
            else 0
        else 0
    + ν * α ^ 2 * ∑ j : Fin n,
        if k ≤ (j : ℕ) then ‖Gfun s (Z ω s j)‖ ^ 2 else 0

/-- Absolute-source pairing: the scalar source above, in absolute value, against a
nonnegative test `ψ ≥ 0`. -/
noncomputable def trkH2_absSourcePair (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (ν : ℝ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ψ : (Fin k → Phase) → ℝ) : ℝ :=
  ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
    |trkH2_source φ N ν E k hk α u Gfun Z s ω|
    * |ψ (fun i : Fin k => Z ω s (Fin.castLE hk i))|
    ∂(sampleLaw n fIn W)

/-- **Block H2** (TeX lines 271--295): the exponentially weighted marginals `h_k`, for
`α ∈ {0, ±a²}`, satisfy the weak forward inequality with the smooth field `E`, the
internal force `A_ij/N`, diffusion `ν`, the projected velocity flux and the absolute
value of the three scalar source terms; the killing measure is non-positive and is
therefore omitted from the upper bound. -/
def trkH2All : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH2_Mollifier φ →
  ∀ (b M0 : ℝ), 0 < b → 0 < M0 →
  ∀ (L0 : ℝ), 2 * b + 1 < L0 →
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
    IsData T C0 m κ ν fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ),
    trkH2_Backward ν t E u Gfun →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH2_a N) ^ 2 ∨ α = -((trkH2_a N) ^ 2)) →
  ∀ ψ : (Fin k → Phase) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
  ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ t → t ≤ T →
    ∫ z, ψ z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t r)
      ≤ ∫ z, ψ z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
        + ∫ q in s..r, (
            (∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
              ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q))
            + trkH2_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q ψ
            + trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t q ψ)

end VPFPChaos.Tracking.Interface
