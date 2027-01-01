module

public import VPFPChaos.Tracking.Interface.F1
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.Interface.A2
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Interface F2: response formula `eq:response` and point bound `eq:point`

This file states the target of block F2 of `PLAN.md` (frozen TeX lines 361--393) as
`trkF2All : Prop` in the namespace `VPFPChaos.Tracking.Interface`.

It fixes the reference flow `G` of the fixed-noise reference equation, the linear
response objects `M_{s,t}`, `Q_{s,t}`, and states:
* the response formula `eq:response` (componentwise),
* the uniform bias bound `O(a)`,
* the exponential tails for `R_t(y)` and `(φ_a * R_t)(X_i(t))`,
* the point estimate `eq:point`: `sup_{t,y} ‖χ_t D_t(y)‖_{L²(ℙ)} ≲ B L`.

The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos.Tracking CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The type of two-parameter fixed-noise reference flows. -/
abbrev trkF2_FlowMap := ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase

/-- The reference equation on `[s,t]` from the phase `z`, with the noise increment
`noiseAt w u - noiseAt w s`. -/
structure trkF2_IsRefFrom (ν : ℝ) (E : ℝ → Pos → Pos) (s t : ℝ) (z : Phase)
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

/-- A two-parameter fixed-noise reference flow: every `G s t z w` solves the reference
equation on `[s,t]` from the phase `z` with the noise increment `noiseAt w · - noiseAt w s`.
The frozen `IsRef`/`IsSol` shapes are respected: no extra start field is added; at `t = 0`
the velocity equation keeps the term `√(2ν) • noiseAt w 0`, and the flow is indexed by the
starting time `s` with the noise increment. -/
structure trkF2_Flow (ν T : ℝ) (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos))
    (G : trkF2_FlowMap) : Prop where
  /-- Every `G s t z w` solves the reference equation on `[s,t]`. -/
  isRefFrom : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (z : Phase) (w : C(ℝ≥0, Pos)),
    trkF2_IsRefFrom ν E s t z w (G s t z w)
  /-- Measurability of the terminal position in the noise, so the Bochner integrals
  defining `u`, `G`, `Q` and the response term are not default values. -/
  aemeasurable : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
    AEMeasurable (fun w : C(ℝ≥0, Pos) => (G s t z w) t) W

/-- The law `ρ_t` of the reference position at time `t`. -/
noncomputable def trkF2_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- The `k`-th component of `(K * φ_a)(y - x)`. -/
noncomputable def trkF2_Ja (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (k : Fin 3) : ℝ :=
  (trkF1_kernelConv (fun z => trkF1_phiA φ a z) (y - x)) k

/-- `m_t(y) = ∫ J_a(y, x) ρ_t(dx)` (one coordinate chosen by `k`). -/
noncomputable def trkF2_m (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) (y : Pos)
    (k : Fin 3) : ℝ :=
  ∫ x, trkF2_Ja φ a y x k ∂(trkF2_rho fIn W γ t)

/-- `u(s,z) = P_{s,t} J_a(z)` averaged over the reference noise `W`. -/
noncomputable def trkF2_u (φ : Pos → ℝ) (a : ℝ) (W : Measure C(ℝ≥0, Pos))
    (G : trkF2_FlowMap) (s t : ℝ) (y : Pos) (k : Fin 3)
    (z : Phase) : ℝ :=
  ∫ w : C(ℝ≥0, Pos), trkF2_Ja φ a y ((G s t z w) t).1 k ∂W

/-- `G(s,z) = ∇_v u(s,z)` as a continuous linear functional on velocity vectors. -/
noncomputable def trkF2_Gu (φ : Pos → ℝ) (a : ℝ) (W : Measure C(ℝ≥0, Pos))
    (G : trkF2_FlowMap) (s t : ℝ) (y : Pos) (k : Fin 3)
    (z : Phase) : Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun v : Pos => trkF2_u φ a W G s t y k (z.1, v)) z.2

/-- `D_t = K_a * μ_t - E_t` for an `n`-particle configuration path. -/
noncomputable def trkF2_D (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (y : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ a (y - (Z t j).1) - E t y

/-- `K_a * ρ_t`. -/
noncomputable def trkF2_KaRho (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ)
    (y : Pos) : Pos :=
  ∫ x, trkF1_Ka φ a (y - x) ∂(trkF2_rho fIn W γ t)

/-- The remainder `R_t(y)` of the backward test (one component `k`). -/
noncomputable def trkF2_R (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (G : trkF2_FlowMap) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (y : Pos) (k : Fin 3) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin n,
    (trkF2_Ja φ a y (Z t i).1 k - trkF2_m φ a fIn W γ t y k
      - ∫ s in (0 : ℝ)..t,
          (trkF2_Gu φ a W G s t y k (Z s i)) (trkF1_c φ a N E Z s i))

/-- The distributional convolution `φ_a * DK * Q`, using A2's absolutely convergent
pairing with `Dφ_a`; the raw `DK` integral is not used. -/
noncomputable abbrev trkF2_DKQ (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) (y : Pos) : Pos :=
  trkA2_DKQ φ a Q y

/-- The derivative of the reference flow in the initial velocity. -/
noncomputable def trkF2_J (G : trkF2_FlowMap) (s t : ℝ)
    (z : Phase) (w : C(ℝ≥0, Pos)) : Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v : Pos => ((G s t (z.1, v) w) t).1) z.2

/-- `Q_{s,t} = N^{-1} ∑_i φ_a(· - Y_i) J_i c_i(s)` for a fresh noise tuple `w'`. -/
noncomputable def trkF2_Q (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (G : trkF2_FlowMap) {n : ℕ} (Z : ℝ → Config n)
    (s t : ℝ) (w' : Fin n → C(ℝ≥0, Pos)) (y : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ i : Fin n,
    (trkF1_phiA φ a (y - ((G s t (Z s i) (w' i)) t).1)) •
      ((trkF2_J G s t (Z s i) (w' i)) (trkF1_c φ a N E Z s i))

/-- The expectation `E'[φ_a * DK * Q_{s,t}](y)` over the fresh noises, one component `k`. -/
noncomputable def trkF2_respTerm (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) (G : trkF2_FlowMap) {n : ℕ}
    (Z : ℝ → Config n) (s t : ℝ) (y : Pos) (k : Fin 3) : ℝ :=
  ∫ w' : Fin n → C(ℝ≥0, Pos),
    (trkF2_DKQ φ a (trkF2_Q φ a N E G Z s t w') y) k
    ∂(Measure.pi fun _ : Fin n => W)

/-- The spatial convolution `(φ_a * R_t)(x)` of the remainder, component `k`. -/
noncomputable def trkF2_phiR (φ : Pos → ℝ) (a : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (G : trkF2_FlowMap) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) (t : ℝ) (x : Pos) (k : Fin 3) : ℝ :=
  ∫ y, trkF1_phiA φ a (x - y) * trkF2_R φ a fIn W γ G N E Z t y k

/-- **Block F2** (TeX lines 361--393): the response formula `eq:response`, the bias
bound `O(a)`, the exponential tails for `R_t(y)` and `(φ_a * R_t)(X_i(t))`, and the
point bound `eq:point`.

The constants `C, c` are chosen before `b, N, ν, n, fIn, W, E, γ, Z`; the lower-range
parameter `L0` may depend on `b`.  The reference flow `G` is constrained by `trkF2_Flow`
(measurable terminal position) and is chosen before and independently of the solution `Z`,
as it only depends on `T, ν, E, W`; the constant `C` may depend on the fixed mollifier `φ` and on `M0`.  The
diffusivity ranges over `InRange L0 ν N`. -/
def trkF2All : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkF1_Mollifier φ → ∀ (M0 : ℝ), 0 < M0 →
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (b : ℝ), 0 < b → ∃ L0 : ℝ, 0 < L0 ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        ∀ (C₀' : ℝ), 0 < C₀' →
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          ∀ (n : ℕ) (_hn : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
            (_hnN : (n : ℝ) ≤ (N : ℝ)),
            ∃ G : trkF2_FlowMap, trkF2_Flow ν T E W G ∧
              -- a.e. agreement with the reference paths of `IsData` (zero-initialised noise)
              (∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 →
                ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) t, G 0 t p.1 p.2 u = γ p u) ∧
              -- bias O(a)
              (∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos,
                ‖((n : ℝ) / (N : ℝ)) • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖
                  ≤ C * trkF1_a N) ∧
              ∀ Z : Config n × Noise n → ℝ → Config n,
                (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
                  -- response formula, componentwise
                  (∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos, ∀ k : Fin 3,
                    ∀ᵐ ω ∂(sampleLaw n fIn W),
                      (trkF2_D φ (trkF1_a N) N E (Z ω) t y) k =
                        (∫ x, trkF1_phiA φ (trkF1_a N) (y - x)
                            * trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t x k)
                          + ((n : ℝ) / (N : ℝ))
                              * (trkF2_KaRho φ (trkF1_a N) fIn W γ t y) k
                          - (E t y) k
                          - ∫ s in (0 : ℝ)..t,
                              trkF2_respTerm φ (trkF1_a N) N E W G (Z ω) s t y k) ∧
                  -- exponential tail for R_t(y), componentwise
                  (∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos, ∀ k : Fin 3,
                    (sampleLaw n fIn W) {ω : Config n × Noise n |
                        t < trkF1_tau φ m N b M0 T E (Z ω) ∧
                        C * trkF1_a N * trkF1_L N <
                          |trkF2_R φ (trkF1_a N) fIn W γ G N E (Z ω) t y k|}
                      ≤ ENNReal.ofReal (C * Real.exp (-c * (trkF1_L N) ^ 3))) ∧
                  -- exponential tail for (φ_a * R_t)(X_i(t))
                  (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin n, ∀ k : Fin 3,
                    (sampleLaw n fIn W) {ω : Config n × Noise n |
                        t < trkF1_tau φ m N b M0 T E (Z ω) ∧
                        C * trkF1_a N * trkF1_L N <
                          |trkF2_phiR φ (trkF1_a N) fIn W γ G N E (Z ω) t
                            ((Z ω t i).1) k|}
                      ≤ ENNReal.ofReal (C * Real.exp (-c * (trkF1_L N) ^ 3))) ∧
                  -- eq:point: L^2 bound at any point
                  (∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos, ∀ k : Fin 3,
                    (∫⁻ ω,
                        ENNReal.ofReal
                          ((trkF1_chi φ m N b M0 T E (Z ω) t
                            * (trkF2_D φ (trkF1_a N) N E (Z ω) t y) k) ^ 2)
                        ∂(sampleLaw n fIn W)) ^ (1 / 2 : ℝ)
                      ≤ ENNReal.ofReal (C * trkF1_B b N * trkF1_L N))

end VPFPChaos.Tracking.Interface
