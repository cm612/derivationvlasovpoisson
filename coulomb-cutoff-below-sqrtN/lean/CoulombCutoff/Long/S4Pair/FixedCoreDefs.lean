module

public import CoulombCutoff.Long.S4Pair.AssemblyAux
public import CoulombCutoff.Long.S4Pair.PairTotal
public import CoulombCutoff.Long.S4Pair.Taylor
public import CoulombCutoff.Long.S4Pair.Active
public import CoulombCutoff.Long.S4Pair.CommonLabel
public import CoulombCutoff.Long.S4Pair.SecondMoment
public import CoulombCutoff.Long.S4Pair.WeightDeriv

/-!
# The fixed-time clause of Proposition 5: shared definitions (node B.2.1, `fixed_time_core`)

Definitions and elementary facts for the proof of `fixed_time_core` (rev3 `eq:fixed`, L668-676,
L1073-1446; node B.2.1) in `Long/S4Pair/FixedCore.lean`.  This module realises no numbered
statement of the paper.

* `PairEnv.DPairForm`: the derivative of `P^l_{ij}` along the shifted dynamics as computed by
  `pair_derivative` (rev3 L1313-1318): `-U_{ij}/N + B^l_{ij} + g^l_{ij}·e_i + g^l_{ji}·e_j
  - h^l_{ij}·d_i - h^l_{ji}·d_j`;
* `PairEnv.weightDerivSum`: `∑_{i<j} (𝔇w_i w_j + w_i 𝔇w_j)(P^τ_{ij} - P^m_{ij})` (B.4.9);
* `PairEnv.DP0Expand`: `𝔇_N P_0` expanded by the product rule (rev3 L1203-1205, L1313-1318);
* `PairEnv.NewGood`: the conjunction of the fixed-time estimates of §4 at the new variables `Z̃`
  that the deterministic step of `eq:fixed` uses (B.4.2, B.4.5, B.4.8-B.4.13 and `eq:rowsB` at
  `Z̃`), with one constant `K` (the `C_A` of the pieces), one exponent `c` (the `≪` exponent) and
  the constant `CU` of the `U^{K_ε - K^τ}` sum (`C A` of `eq:pairtotal`);
* elementary facts: positivity of the scales, `0 ≤ w_i ≤ 1`, `B_i ≥ 0`, and monotonicity of
  `B_{ik}, J_{ik}` in their constant.

Differs from the paper: none (bookkeeping only).

Main declarations: `PairEnv.DPairForm`, `PairEnv.weightDerivSum`, `PairEnv.DP0Expand`,
`PairEnv.NewGood`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

namespace PairEnv

variable (e : PairEnv)

/-- `LogCorrectionBad` for a general observable (rev3 L668-676, L2228-2242; B.2.1, B.7.3): the
configurations satisfying `eq:occ` with constants `C₁, C₂` where `|P(t,Z)| ≤ L^{-c₁} p` or
`|𝓡(t,Z) - Q(t,Z)| ≤ C A p + R(t,Z)` fails, `𝓡 = e.Rcal`. -/
def CorrectionBad {N : ℕ} (P Q R : ℝ → Config N → ℝ) (β κ C c₁ A C₁ C₂ t : ℝ) :
    Set (Config N) :=
  {Z | OccupationCondition β C₁ C₂ Z ∧
    (lScale N ^ (-c₁) * pLong β κ N < |P t Z| ∨
      C * A * pLong β κ N + R t Z < |e.Rcal t Z - Q t Z|)}

/-- For the score `CorrectionBad` is `LogCorrectionBad`. -/
theorem correctionBad_score (h : e.obs = .score) {N : ℕ} (P Q R : ℝ → Config N → ℝ)
    (β κ C c₁ A C₁ C₂ t : ℝ) :
    e.CorrectionBad P Q R β κ C c₁ A C₁ C₂ t =
      LogCorrectionBad e.ω e.f e.g e.Kε P Q R β κ C c₁ A C₁ C₂ t := by
  unfold CorrectionBad LogCorrectionBad
  simp only [e.Rcal_score h]

/-- The derivative of `P^l_{ij}` along the shifted dynamics (rev3 L1313-1318), the right-hand side
of `pair_derivative`: `-U^{K^τ}_t(z̃_i, z̃_j)/N + B^l_{ij} + g^l_{ij}·e_i + g^l_{ji}·e_j
- h^l_{ij}·d_i - h^l_{ji}·d_j`, `d = velocityShift(Z̃)`. -/
noncomputable def DPairForm (N : ℕ) (l t : ℝ) (Zn : Config N) (ev : Fin N → Pos) (i j : Fin N) :
    ℝ :=
  -(e.ctx.Ukernel (e.Ktau N) t (Zn i) (Zn j)) / N + e.primB N l t (Zn i) (Zn j) +
    inner ℝ (e.gP N l t (Zn i) (Zn j)) (ev i) + inner ℝ (e.gP N l t (Zn j) (Zn i)) (ev j) -
    inner ℝ (e.hP N l t (Zn i) (Zn j)) (e.dRow N t Zn i) -
    inner ℝ (e.hP N l t (Zn j) (Zn i)) (e.dRow N t Zn j)

/-- The weight-derivative sum `∑_{i<j} (𝔇w_i w_j + w_i 𝔇w_j)(P^τ_{ij} - P^m_{ij})` (rev3
L1231-1254; the quantity of the last clause of `dot_weight_long`, B.4.9). -/
noncomputable def weightDerivSum (N : ℕ) (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (e.DNew N (fun s Y => e.weight N s Y i) t Zn ev * e.weight N t Zn j +
      e.weight N t Zn i * e.DNew N (fun s Y => e.weight N s Y j) t Zn ev) *
    (e.primP N (tauLong e.β e.κ N) t (Zn i) (Zn j) - e.primP N (mLong e.β e.κ N) t (Zn i) (Zn j))

/-- `𝔇_N P_0` expanded by the product rule (rev3 L1203-1205, L1313-1318):
`∑_{i<j} (𝔇(w_i w_j)(P^τ - P^m) + w_i w_j 𝔇P^τ + (1 - w_i w_j) 𝔇P^m)`, with `𝔇P^l = DPairForm`. -/
noncomputable def DP0Expand (N : ℕ) (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) : ℝ :=
  e.weightDerivSum N t Zn ev + ∑ i, ∑ j ∈ Finset.Ioi i,
    (e.weight N t Zn i * e.weight N t Zn j * e.DPairForm N (tauLong e.β e.κ N) t Zn ev i j +
      (1 - e.weight N t Zn i * e.weight N t Zn j) * e.DPairForm N (mLong e.β e.κ N) t Zn ev i j)

end PairEnv

/-- The fixed-time estimates of §4 at the new variables `Zn` used by the deterministic step of
`eq:fixed` (rev3 L1073-1446; B.2.1), with constant `K`, `≪` exponent `c`, loss `L^σ`, the constant
`Cb` of `B, J`, and the constant `CU` of `N⁻¹ |∑_{i<j} U^{K_ε - K^τ}| ≤ CU p` (`eq:pairtotal`):
`|P_0 - ∑ P^τ| ≪ p` (B.4.10), `|∑ P^τ| + |∑ B^τ| ≪ p` (B.4.5), `|T_1| ≼ ∑ B_i²` (B.4.11),
`J_i ≤ 1/4` (`eq:rowsB` at `Z̃`, so that `eq:res` is a contraction), and for every `e` solving
`eq:res` and every maximal row-good `𝒢`: `∑ B_i (|e_i| + B_i) ≪ p`, `eq:replace` (B.4.11), the
weight-derivative sum `≪ p` (B.4.9), `eq:active` (B.4.8: `|𝒢ᶜ| ≼ p`, `w = 1` on `𝒢`, the rows of
`g^τ, h^τ, C, q` at labels of `𝒢`), the absolute rows of `B^τ` (B.4.10), the common-label
reductions (B.4.12) and the colouring count (B.4.13). -/
structure PairEnv.NewGood (e : PairEnv) (N : ℕ) (t : ℝ) (Zn : Config N) (Cb σ K c CU : ℝ) :
    Prop where
  /-- `|P_0 - ∑_{i<j} P^τ_{ij}| ≪ p` (B.4.10). -/
  P0_sub : |e.P0 N t Zn - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn| ≤
    K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- `|∑ P^τ| + |∑ B^τ| ≪ p` (B.4.5). -/
  pair_P : |pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn| +
      |pairwiseSum (e.primB N (tauLong e.β e.κ N) t) Zn| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- `N⁻¹ |∑ U^{K_ε - K^τ}| ≤ CU p` (B.4.5). -/
  pair_U : (N : ℝ)⁻¹ * |pairwiseSum (e.UDiff N t) Zn| ≤ CU * pLong e.β e.κ N
  /-- `|T_1| ≼ ∑ B_i²` (B.4.11). -/
  T1_le : |e.T1 N t Zn| ≤ K * lScale N ^ σ * ∑ i, e.Bi Cb N t Zn i ^ 2
  /-- `J_i ≤ 1/4` (`eq:rowsB` at the new variables). -/
  Ji_le : ∀ i, e.Ji Cb N t Zn i ≤ 1 / 4
  /-- `∑ B_i (|e_i| + B_i) ≪ p` (B.4.11). -/
  Bi_ei : ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∑ i, e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i) ≤ K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- `eq:replace` (B.4.11). -/
  replace : ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    |e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn| ≤
      K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- The weight-derivative sum is `≪ p` (B.4.9). -/
  weight_deriv : ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    |e.weightDerivSum N t Zn ev| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- `eq:active` and the omitted set (B.4.8), at the labels of `𝒢`. -/
  active : ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
    ((𝒢ᶜ.card : ℕ) : ℝ) ≤ K * lScale N ^ σ * pLong e.β e.κ N ∧
    (∀ i ∈ 𝒢, e.weight N t Zn i = 1) ∧
    (∀ i ∈ 𝒢,
      ∑ j ∈ Finset.univ.erase i, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
          ‖e.gP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
        K * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
      ∑ j ∈ Finset.univ.erase i, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
          ‖e.hP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
        K * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
      ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ + e.qLab Cb N t Zn i ≤
        K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N))
  /-- The absolute rows of `B^τ` are `≪ 1` (B.4.10). -/
  rows_Btau : ∀ i, ∑ j ∈ Finset.univ.erase i,
      (|e.primB N (tauLong e.β e.κ N) t (Zn i) (Zn j)| +
        |e.primB N (tauLong e.β e.κ N) t (Zn j) (Zn i)|) ≤ K * lScale N ^ σ * lScale N ^ (-c)
  /-- Position terms reduce to the triple sum (B.4.12). -/
  pos_common : ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.dik N t (Zn i) (Zn k)))| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- Velocity terms reduce to the triple sum (B.4.12). -/
  vel_common : ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.Cik N t Zn i k))| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N
  /-- All colourings but `3^N N^{-20}` have small colour sums (B.4.13). -/
  colour : ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      (((Finset.univ : Finset (Fin N → Fin 3)).filter (fun ξ =>
        ¬ (|colourSumX (fun i j => e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
              (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
              (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) ∧
          |colourSumX (fun i j => e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
              (fun i k => e.Cik N t Zn i k) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
              (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4))))).card : ℝ) ≤
        (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ))

/-! ### Elementary facts -/

/-- `L ≥ 1` for `N ≥ 1`. -/
theorem fixedCore_one_le_lScale {N : ℕ} (hN : 1 ≤ N) : 1 ≤ lScale N := by
  unfold lScale
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- `p > 0` for `N ≥ 1`. -/
theorem fixedCore_pLong_pos (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < pLong β κ N :=
  Real.rpow_pos_of_pos (fixedCore_lScale_pos hN) _

/-- `0 ≤ w_i ≤ 1`. -/
theorem PairEnv.weight_mem_Icc (e : PairEnv) (hχ : IsCutoffProfile e.χ) (N : ℕ) (t : ℝ)
    (Zn : Config N) (i : Fin N) : 0 ≤ e.weight N t Zn i ∧ e.weight N t Zn i ≤ 1 :=
  hχ.mem_Icc_fixedCore _

/-- `B_{ik} ≥ 0` for `C ≥ 0`, `m ≥ 0`. -/
theorem AvgCtx.bPair_nonneg_fixedCore (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.bPair Cb ε N m t z z' := by
  unfold AvgCtx.bPair
  refine mul_nonneg (div_nonneg hCb (Nat.cast_nonneg _)) ?_
  refine intervalIntegral.integral_nonneg hm fun s _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (add_nonneg hε (norm_nonneg _)) _
  · exact le_refl _

end CoulombCutoff
