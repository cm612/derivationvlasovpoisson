module

public import VPFPChaos.Tracking.Interface.F1
public import VPFPChaos.Tracking.Interface.F2

/-!
# Interface F3: sampling at the particles, Volterra iteration and `eq:stop`

This file states the target of block F3 of `PLAN.md` (frozen TeX lines 395--438) as
`trkF3All : Prop` in the namespace `VPFPChaos.Tracking.Interface`.

It introduces the spatial density `M_{s,t}` of the fresh reference cloud, the
`ℓ_N^r` norm with divisor `N`, the quantity `C_r(t) = ‖χ_t c(t)‖_{L^r(ℙ; ℓ_N^r)}`,
the survival stop predicate and the mesh modulus predicate, and bundles:
* `M_{s,t} ≲ a^{-3}` and the density failure probability `≤ C e^{-cL²}`,
* the Volterra inequality `eq:volterra`,
* the iterated bound `C a L cosh(C_T √r)`,
* the survival bound `N (2 C_r(t) / B)^r ≤ N^{-10}`,
* the modulus `C (N a^{-3} h + h^{1/4})` before exit (mesh step `N^{-5}`),
* the stopping estimate `eq:stop`: `ℙ(τ ≤ T) ≲ N^{-1}`.

The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos.Tracking CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The `r := L^{2/3}` exponent used in block F3. -/
noncomputable def trkF3_r (N : ℕ) : ℝ :=
  (trkF1_L N) ^ (2 / 3 : ℝ)

/-- The `ℓ_N^r` norm with divisor `N`, also for an `n`-particle subsystem (`n ≤ N`). -/
noncomputable def trkF3_ellNorm (N : ℕ) {n : ℕ} (r : ℝ) (u : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin n, u i ^ r) ^ (1 / r)

/-- The random spatial density `M_{s,t}(x) = N^{-1} ∑_{i=1}^n φ_a(x - Y_i)` of the
fresh reference cloud starting from `Z(s)`. -/
noncomputable def trkF3_M (φ : Pos → ℝ) (a : ℝ) (N : ℕ)
    (G : trkF2_FlowMap) {n : ℕ} (Z : ℝ → Config n) (s t : ℝ)
    (w' : Fin n → C(ℝ≥0, Pos)) (x : Pos) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin n,
    trkF1_phiA φ a (x - ((G s t (Z s i) (w' i)) t).1)

/-- The failure event `‖M_{s,t}‖_∞ > C` for the fresh cloud. -/
def trkF3_densityBad (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (C : ℝ)
    (G : trkF2_FlowMap) {n : ℕ} (Z : ℝ → Config n) (s t : ℝ)
    (w' : Fin n → C(ℝ≥0, Pos)) : Prop :=
  ¬ ∀ x : Pos, |trkF3_M φ a N G Z s t w' x| ≤ C

/-- `C_r(t) = ‖χ_t c(t)‖_{L^r(ℙ; ℓ_N^r)}`, with the divisor `N`. -/
noncomputable def trkF3_Cr (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos) {n : ℕ}
    (Z : Config n × Noise n → ℝ → Config n) (r t : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, (ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
      trkF3_ellNorm N r (fun i : Fin n =>
        ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) ^ r
      ∂(sampleLaw n fIn W)) ^ (1 / r)

/-- The survival event at time `t`: `t < τ` and `max_i |c_i(t)| ≥ B/2`. -/
def trkF3_survBad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) : Prop :=
  t < trkF1_tau φ m N b M0 T E Z ∧
    ∃ i : Fin n, trkF1_B b N / 2 ≤ ‖trkF1_c φ (trkF1_a N) N E Z t i‖

/-- Modulus of `c_i` before exit: `‖c_i(t) - c_i(s)‖ ≤ C (N a^{-3} h + h^{1/4})`
for `s, t < τ` and `h = |t - s|`. -/
def trkF3_modulusOK (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (C : ℝ) {n : ℕ} (Z : ℝ → Config n) : Prop :=
  ∀ i : Fin n, ∀ s t : ℝ, s ∈ Icc (0 : ℝ) T → t ∈ Icc (0 : ℝ) T →
    s < trkF1_tau φ m N b M0 T E Z → t < trkF1_tau φ m N b M0 T E Z →
    ‖trkF1_c φ (trkF1_a N) N E Z t i - trkF1_c φ (trkF1_a N) N E Z s i‖ ≤
      C * ((N : ℝ) * (trkF1_a N) ^ (-3 : ℝ) * |t - s| +
        |t - s| ^ (1 / 4 : ℝ))

/-- **Block F3** (TeX lines 395--438): density bounds for `M_{s,t}`, the Volterra
inequality `eq:volterra`, its iteration, the survival bound with exponent `r = L^{2/3}`,
the mesh modulus before exit, and `eq:stop`.

The constants `M0, C, c, C_T, b, L0` are chosen from `T, C0, m, κ` and the fixed
mollifier `φ`; in particular `C, c, C_T` do not depend on `b`, `b` may be taken large,
and `L0` large enough for `InRange L0 ν N`.
The estimates are uniform over `N ≥ 2`, `InRange L0 ν N`, `fIn, W, E, γ` satisfying
`IsData`, `n` in the subsystem range, and solutions `Z` of the `n`-particle system with
factor `1/N`.  The reference flow `G` is constrained by `trkF2_Flow` and chosen before and
independently of `Z`. -/
def trkF3All : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkF1_Mollifier φ →
      ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (CS : ℝ), 0 ≤ CS → ∀ (C₀' : ℝ), 0 < C₀' →
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∃ CT : ℝ, 0 < CT ∧
      ∃ b : ℝ, 0 < b ∧ ∃ L0 : ℝ, 0 < L0 ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
          ∀ (n : ℕ) (_hn : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
            (_hnN : (n : ℝ) ≤ (N : ℝ)),
            ∃ G : trkF2_FlowMap, trkF2_Flow ν T E W G ∧
              ∀ Z : Config n × Noise n → ℝ → Config n,
                (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
                  -- M_{s,t} ≲ a^{-3}
                  (∀ ω : Config n × Noise n, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
                    ∀ w' : Fin n → C(ℝ≥0, Pos), ∀ x : Pos,
                      |trkF3_M φ (trkF1_a N) N G (Z ω) s t w' x|
                        ≤ C * (trkF1_a N) ^ (-3 : ℝ)) ∧
                  -- density bound: failure probability ≤ C exp(-c L^2)
                  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
                    ((sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W))
                      {q : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos)) |
                        s < trkF1_tau φ m N b M0 T E (Z q.1) ∧
                        trkF3_densityBad φ (trkF1_a N) N C G (Z q.1) s t q.2}
                      ≤ ENNReal.ofReal (C * Real.exp (-c * (trkF1_L N) ^ 2))) ∧
                  -- eq:volterra
                  (∀ t ∈ Icc (0 : ℝ) T,
                    trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
                      ENNReal.ofReal (C * trkF1_a N * trkF1_L N) +
                        ENNReal.ofReal (C * trkF3_r N) *
                          ∫⁻ s in Set.Ioc (0 : ℝ) t,
                            ENNReal.ofReal (t - s) *
                              trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) s) ∧
                  -- iteration cosh
                  (∀ t ∈ Icc (0 : ℝ) T,
                    trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t ≤
                      ENNReal.ofReal
                        (C * trkF1_a N * trkF1_L N *
                          Real.cosh (CT * Real.sqrt (trkF3_r N)))) ∧
                  -- survival bound and its N^{-10} consequence
                  (∀ t ∈ Icc (0 : ℝ) T,
                    (sampleLaw n fIn W) {ω : Config n × Noise n |
                        trkF3_survBad φ m N b M0 T E (Z ω) t}
                      ≤ (N : ℝ≥0∞) *
                          (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
                              ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ∧
                    (N : ℝ≥0∞) *
                        (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
                            ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N)
                      ≤ ENNReal.ofReal ((N : ℝ) ^ (-10 : ℝ))) ∧
                  -- modulus before exit (first crossing at mesh step N^{-5})
                  (∀ᵐ ω ∂(sampleLaw n fIn W),
                    trkF3_modulusOK φ m N b M0 T E C (Z ω)) ∧
                  -- eq:stop: P(τ ≤ T) ≲ N^{-1}
                  (sampleLaw n fIn W) {ω : Config n × Noise n |
                      trkF1_tau φ m N b M0 T E (Z ω) ≤ T}
                    ≤ ENNReal.ofReal (C / (N : ℝ))

end VPFPChaos.Tracking.Interface
