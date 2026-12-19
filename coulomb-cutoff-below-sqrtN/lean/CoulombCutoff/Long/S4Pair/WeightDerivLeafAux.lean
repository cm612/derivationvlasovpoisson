module

public import CoulombCutoff.Long.S4Pair.Active
public import CoulombCutoff.Short.S4Average.Translation
public import CoulombCutoff.Short.S4Average.AssemblyBadAux

/-!
# rev3 §4.3: the derivative of the weights, decomposition (node B.4.9)

Auxiliary to `WeightDeriv.lean` (rev3 L1231-1254); realises no numbered statement of rev3 by
itself.  The five clauses of `WeightDerivStatement` are reduced to two probabilistic leaves, one
deterministic exponent count, the row-good set of `rowGood_exists_long` (B.4.8) and deterministic
facts proved here:
* `weightDeriv_abs_long` (leaf, risk M): `|\dot w_i| ≼ m⁻¹ + m M_1/ε + τ M_1/r_0` (L1238-1240);
* `weight_row_sum_long` (leaf, risk H): for `w_i > 0`, `l ∈ {m, τ}`,
  `|∑_{j≠i} w_j P^l_{ij}| ≼ D_0(1/(Nε) + b/(N r_0²)) + τ b + √(pτ/N) + p/(N b)` (L1241-1250);
* `wd_exponent_gap` (leaf, risk L): the product of the two right-hand sides is `≲ L^{-c}`
  (L1250-1252, "the derivative costs at most `L^{21-a_0/2-27κ/2}`, and `y ≤ a_0/2`");
* proved: `w_i ∈ {0, 1} ⇒ \dot w_i = 0` (`0 ≤ χ ≤ 1`, so the point is a local extremum of
  `(s, Y) ↦ w_i(s, Y)`, Fermat; no a.e. needed), `P^l` symmetric (`K_ε` odd), the nonnegativity of
  the two right-hand sides.

Notation: `wdX1`, `wdX3` are the right-hand sides of L1240 and L1243-1245 without the subpower;
`b = L^{-16}` is written out (it is `blong`, defined downstream in `WeightDeriv.lean`).

Main declarations: `wdX1`, `wdX3`, `WeightDerivAbsStatement`, `weightDeriv_abs_long`,
`WeightRowSumStatement`, `weight_row_sum_long`, `wd_exponent_gap`,
`PairEnv.wdLeaf_DNew_weight_eq_zero`, `PairEnv.wdLeaf_primP_symm`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `m⁻¹ + m M_1/ε + τ M_1/r_0`, the bound of `|\dot w_i|` (L1240) without the subpower. -/
noncomputable def wdX1 (β κ : ℝ) (N : ℕ) : ℝ :=
  (mLong β κ N)⁻¹ + mLong β κ N * M1Long β N / cutoffScale β N +
    tauLong β κ N * M1Long β N / r0Long β κ N

/-- `D_0(1/(Nε) + b/(N r_0²)) + τ b + √(pτ/N) + p/(N b)` with `b = L^{-16}`, the bound of the
weighted rows `|∑_{j≠i} w_j P^l_{ij}|` (L1243-1245) without the subpower. -/
noncomputable def wdX3 (β κ : ℝ) (N : ℕ) : ℝ :=
  D0Long κ N * (((N : ℝ) * cutoffScale β N)⁻¹ +
      lScale N ^ (-(16 : ℝ)) / ((N : ℝ) * r0Long β κ N ^ 2)) +
    tauLong β κ N * lScale N ^ (-(16 : ℝ)) +
    Real.sqrt (pLong β κ N * tauLong β κ N / N) +
    pLong β κ N / ((N : ℝ) * lScale N ^ (-(16 : ℝ)))

/-- `L^σ ≥ 0`. -/
theorem wdLeaf_lScale_rpow_nonneg (N : ℕ) (σ : ℝ) : 0 ≤ lScale N ^ σ := by
  unfold lScale
  positivity

/-- `wdX1 ≥ 0`. -/
theorem wdX1_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ wdX1 β κ N := by
  unfold wdX1 mLong M1Long cutoffScale r0Long tauLong lScale
  positivity

/-- `wdX3 ≥ 0`. -/
theorem wdX3_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ wdX3 β κ N := by
  have hL : ∀ σ : ℝ, 0 ≤ lScale N ^ σ := wdLeaf_lScale_rpow_nonneg N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hε : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  have hr : 0 ≤ r0Long β κ N := by
    unfold r0Long tauLong
    exact Real.rpow_nonneg (mul_nonneg hN (hL _)) _
  have hτ : 0 ≤ tauLong β κ N := hL _
  have hp : 0 ≤ pLong β κ N := hL _
  have hD : 0 ≤ D0Long κ N := hL _
  unfold wdX3
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hD (add_nonneg
    (inv_nonneg.2 (mul_nonneg hN hε)) (div_nonneg (hL _) (mul_nonneg hN (pow_nonneg hr 2)))))
    (mul_nonneg hτ (hL _))) (Real.sqrt_nonneg _)) (div_nonneg hp (mul_nonneg hN (hL _)))

/-- **Clause 1 of B.4.9** (leaf, risk M; rev3 L1235-1240): with parameter `A` on `eq:occ`, for
every `ev` solving `eq:res`, `|\dot w_i| ≤ C_A L^σ (m⁻¹ + m M_1/ε + τ M_1/r_0)`.
Informal proof: `\dot w_i = χ'(D_0⁻¹ S_i) D_0⁻¹ 𝔇 S_i`, `S_i = ∑_{k≠i}(H + Z^*)_{ik}`, `|χ'| ≲ 1`,
and `S_i ≤ 2 D_0` where `χ' ≠ 0` (`rowS_lt_of_weight_pos`).  `H = I/(1+I)`, `I = 𝓘_τ(r_0²(r_0² +
|R_s|²)^{-3/2})`, `Z^* = (N m A_*)⁻¹ 𝓘_m((ε² + |R_s|²)⁻¹)`: along the characteristics the time
derivative is the translation in `𝓘_l`, which after integration by parts costs `l⁻¹` times the
integral up to `O(N^{-50})` at the endpoints (the weight `e^{-|s|/m}` and the truncation at
`|s| ≤ m log² N`); the residual drift of the shifted dynamics (`d_i`, `e_i`) differentiates the
integrand in position (relative cost `C/r_0`, resp. `C/ε`) and in velocity (an extra `C|s|`); by
`eq:each` (`max_i(|d_i| + |e_i|) ≼ M_1`, B.4.6) and `S_i ≤ 2 D_0` this gives `m⁻¹ + τ M_1/r_0`
for `H` and `m⁻¹ + m M_1/ε` for `Z^*`.  Probabilistic only through `eq:each`. -/
def WeightDerivAbsStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∀ i, |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| ≤ CA * lScale N ^ σ * wdX1 e.β e.κ N

/-- rev3 L1235-1240 (leaf of B.4.9, risk M); see `WeightDerivAbsStatement`. -/
theorem weightDeriv_abs_long : WeightDerivAbsStatement := by
  sorry

/-- **Clause 3 of B.4.9** (leaf, risk H; rev3 L1241-1250): with parameter `A` on `eq:occ`, for
`w_i > 0` and `l ∈ {m, τ}`, `|∑_{j≠i} w_j P^l_{ij}| ≤ C_A L^σ (D_0(1/(Nε) + b/(N r_0²)) + τ b +
√(pτ/N) + p/(N b))`, `b = L^{-16}`.
Informal proof: split `P^l = P^l χ_{<b} + P^l χ_{≥b}` smoothly at `|R| = b` and centre each piece.
Below `b`: `|P^l_{ij}| ≲ τ M H_{ij} + …` by `eq:cap` and `eq:visit` (`active_pair_long`), summed
with `S_i ≤ 2 D_0` (`rowS_lt_of_weight_pos`) gives `D_0(1/(Nε) + b/(N r_0²))`, and the one-body
(centring) term is `≲ τ b`.  Above `b`: signed Bernstein for the full row `∑_{j≠i} P^l_{ij}χ_{≥b}`
with the row bound `eq:rowg` (B.4.4) gives `√(pτ/N)` with probability `1 - e^{-(A+1)p}`; the weights
`w_j ≠ 1` occur only for `j ∉ 𝒢₀` (`O(p)` labels, `rowGood_exists_long`), each costing
`≼ 1/(N b)`; union bound over `i` and `l`. -/
def WeightRowSumStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
        CA * lScale N ^ σ * wdX3 e.β e.κ N

/-- rev3 L1241-1250 (leaf of B.4.9, risk H); see `WeightRowSumStatement`. -/
theorem weight_row_sum_long : WeightRowSumStatement := by
  sorry

/-- **The product of the two bounds is `≪ 1`** (leaf, risk L; rev3 L1250-1252): for
`β ∈ [1/2, 14/25]`, `κ ∈ (0, 10^{-5})` there are `c > 0`, `C` with
`wdX1 · wdX3 ≤ C L^{-c}` for `N ≥ 2`.
Informal proof: with `L = N^{1/42}`, `ε = L^{-(21+y)}`, `m = L^{-e}`, `τ = L^{-γ}`,
`r_0 = L^{-(42-γ)/2}`, `D_0 = L^{κ/4}`, `p = L^a`, `M_1 = L^{max(a_*,2y)}`, `b = L^{-16}`, both are
finite sums of powers of `L`: `wdX1 = L^e + L^{21+y-e+M} + L^{21+M-3γ/2}` (`M = max(a_*, 2y) ≤ a_0`,
so the last is `≤ L^{21-a_0/2-27κ/2}`, and the first two are smaller as `e_0 ≤ 21 - a_0/2`), and
`wdX3 = L^{κ/4}(L^{y-21} + L^{-16-γ}) + L^{-16-γ} + L^{(κ-42)/2} + L^{a-26}`.  Each of the 15
products has a negative exponent; the critical ones are `L^{21-a_0/2}·L^{κ/4+y-21}` (exponent
`y - a_0/2 - 53κ/4 < 0` since `y ≤ a_0/2`, with equality at `y = 7/3`, saved by `κ > 0`) and
`L^{21-a_0/2}·L^{-16-γ}` (exponent `5 - 3a_0/2 - 45κ/2 ≤ 5 - 3·42/22 < 0`).  Take `c` the least
gap and `C = 15`. -/
theorem wd_exponent_gap {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → wdX1 β κ N * wdX3 β κ N ≤ C * lScale N ^ (-c) := by
  sorry

/-- `w_i ∈ {0, 1}` implies `\dot w_i = 0` (rev3 L1252-1253, "`w_i = 0` implies `\dot w_i = 0`
almost everywhere"): since `0 ≤ χ ≤ 1`, the point `(t, Z̃)` is a global extremum of
`(s, Y) ↦ w_i(s, Y)`, so the Fréchet derivative vanishes there (`IsLocalMin.fderiv_eq_zero`); this
holds at every point, not only almost everywhere. -/
theorem PairEnv.wdLeaf_DNew_weight_eq_zero (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ}
    (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) (i : Fin N)
    (h : e.weight N t Zn i = 0 ∨ e.weight N t Zn i = 1) :
    e.DNew N (fun s Y => e.weight N s Y i) t Zn ev = 0 := by
  have hb : ∀ s (Y : Config N), 0 ≤ e.weight N s Y i ∧ e.weight N s Y i ≤ 1 := fun s Y =>
    hχ.mem_Icc_fixedCore _
  show fderiv ℝ (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn)
    (1, e.shiftedVel N t Zn ev) = 0
  rcases h with h | h
  · have hm : IsLocalMin (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn) :=
      Filter.Eventually.of_forall fun q => by
        show e.weight N t Zn i ≤ e.weight N q.1 q.2 i
        rw [h]
        exact (hb q.1 q.2).1
    rw [hm.fderiv_eq_zero]
    rfl
  · have hm : IsLocalMax (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn) :=
      Filter.Eventually.of_forall fun q => by
        show e.weight N q.1 q.2 i ≤ e.weight N t Zn i
        rw [h]
        exact (hb q.1 q.2).2
    rw [hm.fderiv_eq_zero]
    rfl

/-- `K^τ` of the environment is odd (as `PairEnv.comm_Ktau_neg`, which lives downstream). -/
theorem PairEnv.wdLeaf_Ktau_neg (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (x : Pos) : e.Ktau N (-x) = -e.Ktau N x := by
  unfold PairEnv.Ktau PairEnv.Kcut kernelCut
  rw [norm_neg, hK.odd x, smul_neg]

/-- `P^l` of the environment is symmetric (`K_ε` odd; as `PairEnv.comm_primP_symm`, which lives
downstream). -/
theorem PairEnv.wdLeaf_primP_symm (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (l t : ℝ) (a b : Phase) : e.primP N l t a b = e.primP N l t b a := by
  unfold PairEnv.primP AvgCtx.primPQ
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [AvgCtx.Ukernel]
  rw [UQ_symm_odd _ _ _ (e.wdLeaf_Ktau_neg hK N)]

end CoulombCutoff
