module

public import VPFPChaos.Tracking.Interface.R1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface R2: the excess at a fixed time (`eq:excess`, `eq:stars`)

This file states the target of block R2 of `VPFP-tracking.tex` (L657-710): the
uniform-in-time `L^p` bound `eq:excess` for the excess of `ℬ_p(t)` over `C_p ℓ`
on the good event `𝒢 = {τ > T}`, and the neighbour-count estimate `eq:stars`
behind it.  The stopped hierarchy quantities `r_i`, `U`, `Λ`, `ℬ_p` are the
ones defined in `VPFPChaos.Tracking.Interface.R1`; this file supplies the
stopping time `τ`, the fixed-noise field `D_t = K_a * μ_t - E_t`, the good event
`𝒢`, the empirical neighbour counts and star weights, and the resulting
propositions.  The file contains only `def ... : Prop` targets, with no proofs.

Main declarations: `trkR2D`, `trkR2Tau`, `trkR2Good`, `trkR2Rho`, `trkR2X`,
`trkR2Y`, `trkR2Bp`, `trkR2ExcessFn`, `trkR2Excess`, `trkR2NbrCount`,
`trkR2StarWeight`, `trkR2StarLHS`, `trkR2StarRHS`, `trkR2Stars`, `trkR2All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- `|x|^{-1}` as an extended nonnegative number, `⊤` at `x = 0`. -/
noncomputable def trkR2InvLen (x : Pos) : ℝ≥0∞ :=
  if ‖x‖ = 0 then ⊤ else ENNReal.ofReal ‖x‖⁻¹

/-- The initial inverse-distance restriction
`max_i N^{-1} ∑_{j ≠ i} |X_i - X_j|^{-1} ≤ M_0`. -/
def trkR2InitOK (N : ℕ) (M0 : ℝ) (X : Fin N → Pos) : Prop :=
  ∀ i : Fin N, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      trkR2InvLen (X i - X j) ≤ ENNReal.ofReal M0

/-- The fixed-noise field `D_t = K_a * μ_t - E_t` of the stopped hierarchy. -/
noncomputable def trkR2D (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (Z : ℝ → Config N) (t : ℝ) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, trkR1Ka φ (trkR1LittleA N) (x - (Z t j).1) - E t x

/-- `c_i(t) = D_t(X_i(t))`. -/
noncomputable def trkR2C (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    (Z : ℝ → Config N) (t : ℝ) (i : Fin N) : Pos :=
  trkR2D φ N E Z t (Z t i).1

/-- The stopping level `B = a exp(b L^{1/3})`. -/
noncomputable def trkR2B (b : ℝ) (N : ℕ) : ℝ :=
  trkR1LittleA N * Real.exp (b * (trkR1LogN N) ^ (1 / 3 : ℝ))

/-- The spatial exponent `J = 2 + 2/(m - 3)`, satisfying `J > 1 + 2/(m - 3)`. -/
noncomputable def trkR2J (m : ℝ) : ℝ :=
  2 + 2 / (m - 3)

/-- The stopping conditions of the stopped hierarchy (excluding the initial
restriction): `|c_i| ≥ B`, `|V_i| ≥ N`, `|X_i| ≥ N^J`, or `|X_i - X_j| ≤ N^{-4}`. -/
def trkR2Bad (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    (Z : ℝ → Config N) (t : ℝ) : Prop :=
  (∃ i : Fin N, trkR2B b N ≤ ‖trkR2C φ N E Z t i‖)
    ∨ (∃ i : Fin N, (N : ℝ) ≤ ‖(Z t i).2‖)
    ∨ (∃ i : Fin N, (N : ℝ) ^ (trkR2J m) ≤ ‖(Z t i).1‖)
    ∨ (∃ i j : Fin N, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ))

/-- The stopping time `τ`: `0` if the initial restriction fails, otherwise the first
time in `[0,T]` at which a stopping condition holds, and `T+1` if none occurs. -/
noncomputable def trkR2Tau (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) (Z : ℝ → Config N) : ℝ := by
  classical
  exact if ¬ trkR2InitOK N M0 (fun i : Fin N => (Z 0 i).1) then 0
    else if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E Z t}.Nonempty then
      sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkR2Bad φ m N b E Z t}
    else T + 1

/-- The good event `𝒢 = {τ > T}`. -/
def trkR2Good (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 : ℝ) (T : ℝ)
    (E : ℝ → Pos → Pos) (Z : Config N × Noise N → ℝ → Config N)
    (ω : Config N × Noise N) : Prop :=
  T < trkR2Tau φ m N b M0 T E (Z ω)

/-- The spatial law `ρ_t` of the reference position at time `t`. -/
noncomputable def trkR2Rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- The interacting positions `X(t)`. -/
noncomputable def trkR2X {N : ℕ} (Z : Config N × Noise N → ℝ → Config N)
    (ω : Config N × Noise N) (t : ℝ) : Fin N → Pos :=
  fun i => (Z ω t i).1

/-- The reference positions `Y(t) = \bar X(t)`. -/
noncomputable def trkR2Y {N : ℕ}
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N)
    (t : ℝ) : Fin N → Pos :=
  fun i => (γ (ω.1 i, ω.2 i) t).1

/-- `ℬ_p(t)` of `eq:sample`, evaluated at the time-`t` configurations. -/
noncomputable def trkR2Bp {N : ℕ} (φ : Pos → ℝ) (M p : ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config N × Noise N → ℝ → Config N) (t : ℝ) (ω : Config N × Noise N) : ℝ≥0∞ :=
  trkR1B φ M p N (trkR2X Z ω t) (trkR2Y γ ω t) (trkR2Rho fIn W γ t)

/-- The integrand of `eq:excess`: `1_𝒢 (ℬ_p(t) - C_p ℓ)_+`. -/
noncomputable def trkR2ExcessFn {N : ℕ} (φ : Pos → ℝ) (m b M M0 : ℝ) (p Cp : ℝ)
    (T : ℝ) (E : ℝ → Pos → Pos) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config N × Noise N → ℝ → Config N) (t : ℝ)
    (ω : Config N × Noise N) : ℝ≥0∞ := by
  classical
  exact if trkR2Good φ m N b M0 T E Z ω then
    trkR2Bp φ M p fIn W γ Z t ω - ENNReal.ofReal (Cp * trkR1Ell N)
  else 0

/-- **R2 target `eq:excess`.** Uniformly in `t ∈ [0,T]`, the `L^p` norm on the good
event of the excess of `ℬ_p(t)` over `C_p ℓ` is at most `C ℓ N^{-(3/p-2)/10}`. -/
def trkR2Excess : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkR1IsMollifier φ →
      ∀ (M M0 : ℝ), 0 < M → 0 < M0 →
        ∀ (b : ℝ), 0 < b →
          ∃ L0 : ℝ, 0 < L0 ∧ 2 * b + 1 < L0 ∧
            ∀ (p : ℝ), 1 < p → p < 3 / 2 →
              ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧
                ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
                  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
                    (E : ℝ → Pos → Pos)
                    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                    IsData T C0 m κ ν fIn W E γ →
                    ∀ Z : Config N × Noise N → ℝ → Config N,
                      Solves T ν fIn W Z →
                      ∀ t ∈ Icc (0 : ℝ) T,
                        lpNorm (sampleLaw N fIn W) p
                            (trkR2ExcessFn φ m b M M0 p Cp T E fIn W γ Z t)
                          ≤ ENNReal.ofReal
                              (C * trkR1Ell N * (N : ℝ) ^ (-(3 / p - 2) / 10))

/-- `n_i`: the number of neighbours of `i` within distance `h`. -/
noncomputable def trkR2NbrCount (N : ℕ) (h : ℝ) (X : Fin N → Pos) (i : Fin N) : ℕ :=
  ((Finset.univ.erase i).filter fun j : Fin N => ‖X i - X j‖ < h).card

/-- The weights `b_i` of `eq:stars`: `binom(n_i,j)` for `j=1,2` and
`1_{n_i ≥ j}` for `j>2`. -/
noncomputable def trkR2StarWeight (N : ℕ) (h : ℝ) (X : Fin N → Pos) (j : ℕ)
    (i : Fin N) : ℝ := by
  classical
  exact if j = 1 ∨ j = 2 then
      ((trkR2NbrCount N h X i).choose j : ℝ)
    else if j ≤ trkR2NbrCount N h X i then 1 else 0

/-- `∑_i b_i` for the weights of `eq:stars`. -/
noncomputable def trkR2StarLHS (N : ℕ) (h : ℝ) (X : Fin N → Pos) (j : ℕ) : ℝ :=
  ∑ i : Fin N, trkR2StarWeight N h X j i

/-- The right-hand side `L^4 + N (C N h^3 / j)^j` of `eq:stars`. -/
noncomputable def trkR2StarRHS (C : ℝ) (N : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  (trkR1LogN N) ^ 4 + (N : ℝ) * (C * (N : ℝ) * h ^ 3 / (j : ℝ)) ^ j

/-- **R2 target `eq:stars`.** For `N^{-1} ≤ h ≤ C_* ℓ L^{1/3}` and `j ≥ 1`,
except on a set of probability `O(N^{-12})` on the good event,
`∑_i b_i ≲ L^4 + N (C N h^3 / j)^j`, for the interacting configuration `X(t)`
(using `eq:joint`) and for the reference configuration `Y(t)` (using independence). -/
def trkR2Stars : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkR1IsMollifier φ →
      ∀ (M M0 : ℝ), 0 < M → 0 < M0 →
        ∀ (b : ℝ), 0 < b →
          ∃ L0 : ℝ, 0 < L0 ∧ 2 * b + 1 < L0 ∧
            ∃ Cstar A C Cbad : ℝ,
              0 < Cstar ∧ 0 < A ∧ 0 < C ∧ 0 < Cbad ∧
                ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
                  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
                    (E : ℝ → Pos → Pos)
                    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                    IsData T C0 m κ ν fIn W E γ →
                    ∀ Z : Config N × Noise N → ℝ → Config N,
                      Solves T ν fIn W Z →
                      ∀ t ∈ Icc (0 : ℝ) T,
                        ∀ (h : ℝ) (j : ℕ), (N : ℝ)⁻¹ ≤ h →
                          h ≤ Cstar * trkR1Ell N * (trkR1LogN N) ^ (1 / 3 : ℝ) →
                          1 ≤ j →
                          (sampleLaw N fIn W) {ω : Config N × Noise N |
                              trkR2Good φ m N b M0 T E Z ω ∧
                                A * trkR2StarRHS C N h j
                                  < trkR2StarLHS N h (trkR2X Z ω t) j}
                            ≤ ENNReal.ofReal (Cbad * (N : ℝ) ^ (-12 : ℝ)) ∧
                          (sampleLaw N fIn W) {ω : Config N × Noise N |
                              trkR2Good φ m N b M0 T E Z ω ∧
                                A * trkR2StarRHS C N h j
                                  < trkR2StarLHS N h (trkR2Y γ ω t) j}
                            ≤ ENNReal.ofReal (Cbad * (N : ℝ) ^ (-12 : ℝ))

/-- The exported bundle of block R2: `eq:excess` and `eq:stars`. -/
def trkR2All : Prop := trkR2Excess ∧ trkR2Stars

end VPFPChaos.Tracking.Interface
