module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.Each
public import CoulombCutoff.Long.S4Pair.ActivePairAux

/-!
# rev3 §4.3: `eq:active` and the omitted set, decomposition (node B.4.8)

Decomposition of `active_and_omission_long` (rev3 L1209-1229), generalising rev4 `active_bound`
(A.S4.10) and `goodSet_exists` (A.S4.12).  All of `eq:active` is deterministic once three facts
hold; the sub-leaves are:
* `rowGood_exists_long` (probabilistic, risk M): with parameter `A` on `eq:occ`, some row-good set
  `𝒢₀` (`IsRowGoodLong`) omits `≤ C_A L^σ p` labels (Lemma `delete` for `V/2` and for `H_D`,
  pairs with `Z^* ≥ 1` by `bad_pairs_count`);
* `Y_rows_long` (probabilistic, risk M): absolute row and column sums of `Y` are `O_A(1)`
  (L1102-1103, Bernstein since `p/(N m²) ≪ 1`);
* `active_pair_long` (deterministic, risk M): pairwise
  `|g^τ_{ij}| + |g^τ_{ji}| ≼ τ M H_{ij} + τ²/N`, `|h^τ_{ij}| + |h^τ_{ji}| ≼ M H_{ij} + τ/N`
  (`eq:cap`, `eq:visit`, `r_0 ≥ ε`; = rev4 `gP_tau_le_Hvisit`), `|A_{ik}| ≲ B_{ik}/m`
  (`shift_domination`), `B_{ik}/m ≲ A_* Z^*_{ik}` (L1185), `J_{ik} ≲ (m/ε) B_{ik}` (L1105), and
  `H, Z^* ≥ 0`.
Proved here: `pairFixedTimeShift_and` (generic: two estimates independent of `c₁, C, A` and
monotone in `C_A` combine, at the parameter `A + 1`), `weight_eq_one_of_rowGood` (`w_i = 1` on a
row-good set), `rowS_lt_of_weight_pos`, `sum_le_of_pair`, and `active_core` (the deterministic
derivation of all clauses of `ActiveStatement`, including `#𝒢ᶜ ≤ #𝒢₀ᶜ` by maximality).

Main declarations: `pairFixedTimeShift_and`, `RowGoodExistsStatement`, `rowGood_exists_long`,
`YRowsStatement`, `Y_rows_long`, `ActivePairStatement`, `active_pair_long`,
`weight_eq_one_of_rowGood`, `rowS_lt_of_weight_pos`, `sum_le_of_pair`, `active_consts`, `active_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### A generic combinator for the quantifier shell -/

/-- **Two fixed-time estimates combine** (generic): if `P` and `Q` do not depend on `c₁, C, A`
and are monotone in `C_A`, the shells `PairFixedTimeShift` of `P` and `Q` give that of `P ∧ Q`
(apply both at `A + 1`, take `C_A = max`, and `2 e^{-(A+1)p} ≤ e^{-Ap}` as `p ≥ 1`). -/
theorem pairFixedTimeShift_and
    {P Q : (N : ℕ) → ℝ → ℝ → ℝ → PairEnv → ℝ → Config N → Prop}
    (hPm : ∀ N σ Cb CA CA' e t (Z : Config N), CA ≤ CA' → P N σ Cb CA e t Z →
      P N σ Cb CA' e t Z)
    (hQm : ∀ N σ Cb CA CA' e t (Z : Config N), CA ≤ CA' → Q N σ Cb CA e t Z →
      Q N σ Cb CA' e t Z)
    (hP : PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z => P N σ Cb CA e t Z)
    (hQ : PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z => Q N σ Cb CA e t Z) :
    PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z => P N σ Cb CA e t Z ∧ Q N σ Cb CA e t Z := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₁, hc₁, HP⟩ := hP ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₂, hc₂, HQ⟩ := hQ ω T β c C₀ κ χ W n fin ϕ Cg hD
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨CP, HP⟩ := HP Cb hCb σ hσ
  obtain ⟨CQ, HQ⟩ := HQ Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CA₁, N₁, HP⟩ := HP (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CA₂, N₂, HQ⟩ := HQ (A + 1) (by linarith) C₁ C₂ hC₁
  refine ⟨max CA₁ CA₂, max (max N₁ N₂) 1, fun f φ N Kε hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hN
  have h1 := HP f φ N Kε hS hN1 t ht
  have h2 := HQ f φ N Kε hS hN2 t ht
  unfold ParamExcLong at h1 h2 ⊢
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  have hsub : {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
      ¬ (P N σ Cb (max CA₁ CA₂) e t Z ∧ Q N σ Cb (max CA₁ CA₂) e t Z)} ⊆
      {Z | OccupationCondition β C₁ C₂ Z ∧ ¬ P N σ Cb CA₁ e t Z} ∪
      {Z | OccupationCondition β C₁ C₂ Z ∧ ¬ Q N σ Cb CA₂ e t Z} := by
    intro Z ⟨hO, hZ⟩
    by_cases hp : P N σ Cb CA₁ e t Z
    · refine Or.inr ⟨hO, fun hq => hZ ⟨hPm _ _ _ _ _ _ _ _ (le_max_left _ _) hp,
        hQm _ _ _ _ _ _ _ _ (le_max_right _ _) hq⟩⟩
    · exact Or.inl ⟨hO, hp⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN0 : 1 ≤ N := hN3
  have hp1 : 1 ≤ pLong β κ N :=
    Real.one_le_rpow (lScale_one_le hN0) (by
      have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1])
  set p := pLong β κ N
  have e1 : Real.exp (-((A + 1) * p)) = Real.exp (-(A * p)) * Real.exp (-p) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-p) ≤ 1 / 2 := by
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h7.trans (Real.exp_le_exp.2 hp1))
  rw [e1]
  have := Real.exp_pos (-(A * p))
  nlinarith

/-! ### The sub-leaves -/

/-- Existence of a row-good set omitting `O(p)` labels, with parameter `A` on `eq:occ`
(rev3 L1209-1216, L1263-1269, L1420-1424). -/
def RowGoodExistsStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∃ 𝒢₀ : Finset (Fin N), IsRowGoodLong e N t Zn σ 𝒢₀ ∧
      ((𝒢₀ᶜ.card : ℕ) : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N

/-- Sub-leaf of `active_and_omission_long` (risk M). Informal proof (rev3 L1209-1216,
L1263-1269, L1420-1424; = rev4 `goodSet_exists`): `𝒢₀ = omitGood (V/2) (N^θ) ∩
omitGood (H_D/b) (N^{θ'}) \ {labels with a partner of Z^* ≥ 1}`, `θ < κ/168` (so `2 N^θ ≤ D_0`),
`θ' = κ/168`, `b = C L^{σ/2} τ³ M` the deterministic bound on `H_{g^τ}` (`eq:cap`, `eq:rowg`).
`delete_lemma_symmetric` (B.2.7) applies to `V/2 ∈ [0, 1]` (symmetric; `N ‖V‖_{row,1} ≼ 1` by
`visit_long`) and to `H_D/b ∈ [0, 1]` (symmetric; `N ∫ H_D ≼ τ⁴`, so `N ∫ H_D/b ≼ τ/M ≤ 1`), with
`P_* = p ≥ N^θ`, probability `e^{-c p log N} ≤ e^{-(A+2)p}/3` for large `N`; `bad_pairs_count`
(B.4.7) bounds the third set.  The four conditions of `IsRowGoodLong` then hold: (1) retained
centres have full `V`-row `≤ 2N^θ ≤ D_0`; (2) the `V`-sums over the retained set at every centre
are `≤ 2 N^θ` (symmetry of `V`); (3) by construction; (4) the `H_D`-sums over the retained set are
`≤ N^{θ'} b ≤ D_0 L^σ τ³ M`.  Measurability of `V`, `H_D` (`rowg_measurable_HDg`). -/
theorem rowGood_exists_long : RowGoodExistsStatement := by
  sorry

/-- Absolute row and column sums of `Y_{ik}` are `O_A(1)` with parameter `A` on `eq:occ`
(rev3 L1102-1103). -/
def YRowsStatement : Prop :=
  PairFixedTimeShift fun N _ _ _ _ _ CA e t Zn =>
    (∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Zn i k‖ ≤ CA) ∧
    (∀ k, ∑ i ∈ Finset.univ.erase k, ‖e.Yik N t Zn i k‖ ≤ CA)

/-- Sub-leaf of `active_and_omission_long` (risk M). Informal proof (rev3 L1102-1103):
`‖Y_{ik}‖ ≤ N⁻¹ |K_ε - K^m|(x_i - x_k) + |E_t(x_i)|/(N - 1)`; `|E_t| ≲ 1` (datum bounds of
`referenceDensity`/`f`); `K_ε - K^m` is supported in `|x| ≥ m` with `|K_ε| ≤ C₀ |x|^{-2}`
(`eq:core`), so the summand has mean `≲ 1/N` (`ρ_t ∈ L¹ ∩ L^∞`) and supremum `≲ 1/(N m²)`;
absolute row Bernstein (rev3 L804-809, `eq:bernstein` convention) gives the row and column sums
`≤ C + C_A p/(N m²) ≤ C_A'`, since `p/(N m²) = L^{a + 2e - 42} ≪ 1`. -/
theorem Y_rows_long : YRowsStatement := by
  sorry

/-- Deterministic pairwise bounds for `eq:active` (rev3 L1185, L1219-1224, L1105). -/
def ActivePairStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
      0 ≤ e.Hvis N t z z' ∧ 0 ≤ e.Zstar N t z z' ∧
      ‖e.gP N (tauLong β κ N) t z z'‖ + ‖e.gP N (tauLong β κ N) t z' z‖ ≤
        C * lScale N ^ σ * (tauLong β κ N * MLong β N * e.Hvis N t z z' +
          tauLong β κ N ^ 2 / N) ∧
      ‖e.hP N (tauLong β κ N) t z z'‖ + ‖e.hP N (tauLong β κ N) t z' z‖ ≤
        C * lScale N ^ σ * (MLong β N * e.Hvis N t z z' + tauLong β κ N / N) ∧
      ‖e.Aik N t z z'‖ ≤ C * (e.Bik Cb N t z z' / mLong β κ N) ∧
      e.Bik Cb N t z z' / mLong β κ N ≤ C * (AStarLong β κ N * e.Zstar N t z z') ∧
      e.Jik Cb N t z z' ≤ C * (mLong β κ N / cutoffScale β N) * e.Bik Cb N t z z'

/-- Sub-leaf of `active_and_omission_long` (risk M). Informal proof: `H, Z^* ≥ 0` (integrals of
non-negative functions over `[-l log²N, l log²N]`).  `g^τ, h^τ`: sum `eq:cap` (`cap_bound_long`)
over the `O(log N)` shells `r`; on a shell with a visit to `2r` during `[0, τ]`, `eq:visit`
(`visit_long`) gives `H ≳ min(1, r_0²/r²)/⟨u⟩`, and `|g^τ| ≼ τ/(N r² ⟨u⟩)` (`r ≤ 2τ`) is
`≼ τ M H` for `r ≤ r_0` (`N r² ≥ N ε² = 1/M`) and `≼ τ² H ≤ τ M H` for `r ≥ r_0`
(`τ/(N r²) = τ² r_0²/r²`); without a visit only the one-body terms `≼ τ r/N ≤ τ²/N` remain; `h^τ`
likewise without the factor `τ` (= rev4 `gP_tau_le_Hvisit`, A.S4.10).  `|A_{ik}| ≤ B_{ik}/m` with
the constant of `shift_domination` (B.3.3), rescaled since `B` is linear in `C_b`.
`B_{ik}/m ≤ e C_b A_* Z^*_{ik}`: `B` integrates `(ε + |R_{-s}|)^{-2} ≤ (ε² + |R_{-s}|²)^{-1}` over
`s ∈ [0, m]`, where `e^{-|s|/m} ≥ e^{-1}`, and `m ≤ m log² N`.  `J_{ik} ≤ (m/ε) B_{ik}`:
`(ε + r)^{-3} ≤ ε^{-1} (ε + r)^{-2}` (both integrands continuous in `s`,
`shiftCtx_relPos_neg_continuous`). -/
theorem active_pair_long : ActivePairStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨c1, N1, h1⟩ := active_pair_nonneg ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨c2, N2, h2⟩ := active_pair_g ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨c3, N3, h3⟩ := active_pair_h ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨c4, N4, h4⟩ := active_pair_A ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨c5, N5, h5⟩ := active_pair_B ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨c6, N6, h6⟩ := active_pair_J ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  set C := max 0 (max (max (max c1 c2) (max c3 c4)) (max c5 c6)) with hC
  refine ⟨C, le_max_left _ _, max (max (max N1 N2) (max N3 N4)) (max N5 N6),
    fun f φ N Kε hS hN t ht z z' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, hN5, hN6⟩ := hN
  have hc1 : c1 ≤ C := by simp [hC]
  have hc2 : c2 ≤ C := by simp [hC]
  have hc3 : c3 ≤ C := by simp [hC]
  have hc4 : c4 ≤ C := by simp [hC]
  have hc5 : c5 ≤ C := by simp [hC]
  have hc6 : c6 ≤ C := by simp [hC]
  exact ⟨(h1 f φ N Kε hS hN1 t ht z z' C hc1).1,
    (h1 f φ N Kε hS hN1 t ht z z' C hc1).2,
    h2 f φ N Kε hS hN2 t ht z z' C hc2, h3 f φ N Kε hS hN3 t ht z z' C hc3,
    h4 f φ N Kε hS hN4 t ht z z' C hc4, h5 f φ N Kε hS hN5 t ht z z' C hc5,
    h6 f φ N Kε hS hN6 t ht z z' C hc6⟩

/-! ### Deterministic consequences -/

/-- On a row-good set the weight is one (rev3 L1210-1212): for `i ∈ 𝒢`, `Z^*_{ik} < 1` for all
`k ≠ i` (third row condition), so `∑_{k≠i} (H + Z^*)_{ik} = ∑_{k≠i} V_{ik} ≤ D_0`. -/
theorem weight_eq_one_of_rowGood (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ} (t : ℝ)
    (Zn : Config N) (σ : ℝ) {𝒢 : Finset (Fin N)} (h𝒢 : IsRowGoodLong e N t Zn σ 𝒢)
    (hD : 0 < D0Long e.κ N) {i : Fin N} (hi : i ∈ 𝒢) : e.weight N t Zn i = 1 := by
  obtain ⟨h1, -, h3, -⟩ := h𝒢
  have hrow : e.rowS N t Zn i = ∑ k ∈ Finset.univ.erase i, e.Vvis N t (Zn i) (Zn k) := by
    unfold PairEnv.rowS PairEnv.Vvis
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hlt : e.Zstar N t (Zn i) (Zn k) < 1 := by
      by_contra hc
      exact (h3 i k (Ne.symm hki) (not_lt.1 hc)).1 hi
    rw [min_eq_right hlt.le]
  unfold PairEnv.weight
  refine hχ.eq_one _ ?_
  rw [hrow, inv_mul_le_one₀ hD]
  exact h1 i hi

/-- `w_i > 0` implies `∑_{k≠i} (H + Z^*)_{ik} < 2 D_0` (`χ = 0` on `[2, ∞)`). -/
theorem rowS_lt_of_weight_pos (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ} (t : ℝ)
    (Zn : Config N) (hD : 0 < D0Long e.κ N) {i : Fin N} (hw : 0 < e.weight N t Zn i) :
    e.rowS N t Zn i < 2 * D0Long e.κ N := by
  by_contra hc
  push Not at hc
  have h2 : 2 ≤ (D0Long e.κ N)⁻¹ * e.rowS N t Zn i := by
    rw [le_inv_mul_iff₀ hD]; linarith
  unfold PairEnv.weight at hw
  rw [hχ.eq_zero _ h2] at hw
  exact lt_irrefl _ hw

/-- Summing a pairwise bound `a_j ≤ K (u H_j + v)` over a finite set with `∑ H_j ≤ X`. -/
theorem sum_le_of_pair {ι : Type*} (s : Finset ι) (a H : ι → ℝ) {K u v X : ℝ} (hK : 0 ≤ K)
    (hu : 0 ≤ u) (ha : ∀ j ∈ s, a j ≤ K * (u * H j + v)) (hH : ∑ j ∈ s, H j ≤ X) :
    ∑ j ∈ s, a j ≤ K * (u * X + s.card * v) := by
  calc ∑ j ∈ s, a j ≤ ∑ j ∈ s, K * (u * H j + v) := Finset.sum_le_sum ha
    _ = K * (u * ∑ j ∈ s, H j + s.card * v) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ K * (u * X + s.card * v) := by gcongr

/-- Arithmetic of the constant of `active_core`. -/
theorem active_consts (C CA CY : ℝ) (hC : 0 ≤ C) :
    0 ≤ |CA| + |CY| + 1 + 4 * (C + 1) ^ 2 ∧ 3 * C ≤ |CA| + |CY| + 1 + 4 * (C + 1) ^ 2 ∧
    CY + 1 + 2 * (C ^ 2 + C) ≤ |CA| + |CY| + 1 + 4 * (C + 1) ^ 2 ∧
    2 * C ^ 2 ≤ |CA| + |CY| + 1 + 4 * (C + 1) ^ 2 ∧
    CY + C ^ 2 ≤ |CA| + |CY| + 1 + 4 * (C + 1) ^ 2 ∧ CA ≤ |CA| + |CY| + 1 + 4 * (C + 1) ^ 2 := by
  have h1 := le_abs_self CA
  have h2 := le_abs_self CY
  have h3 := abs_nonneg CA
  have h4 := abs_nonneg CY
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg C]

/-- **The deterministic part of `eq:active`** (rev3 L1209-1229): from the pairwise bounds
(`active_pair_long`), the `Y` rows (`Y_rows_long`) and a row-good set `𝒢₀` with few omissions
(`rowGood_exists_long`), every maximal row-good `𝒢` satisfies all clauses of `ActiveStatement`
with the constant `K = |C_A| + |C_Y| + 1 + 4 (C + 1)²`. -/
theorem active_core (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ} (t : ℝ) (Zn : Config N)
    (σ Cb C CY CA : ℝ) (hC : 0 ≤ C)
    (hτ : 0 < tauLong e.β e.κ N) (hτ1 : tauLong e.β e.κ N ≤ 1) (hM : 1 ≤ MLong e.β N)
    (hD : 1 ≤ D0Long e.κ N) (hAs : 1 ≤ AStarLong e.β e.κ N) (hLσ : 1 ≤ lScale N ^ σ)
    (hm : 0 < mLong e.β e.κ N) (hε : 0 < cutoffScale e.β N) (hp : 0 ≤ pLong e.β e.κ N)
    (hH : ∀ i k, 0 ≤ e.Hvis N t (Zn i) (Zn k)) (hZ : ∀ i k, 0 ≤ e.Zstar N t (Zn i) (Zn k))
    (hg : ∀ i k, ‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
        ‖e.gP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖ ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N * e.Hvis N t (Zn i) (Zn k) +
        tauLong e.β e.κ N ^ 2 / N))
    (hh : ∀ i k, ‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
        ‖e.hP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖ ≤
      C * lScale N ^ σ * (MLong e.β N * e.Hvis N t (Zn i) (Zn k) + tauLong e.β e.κ N / N))
    (hA : ∀ i k, ‖e.Aik N t (Zn i) (Zn k)‖ ≤ C * (e.Bik Cb N t (Zn i) (Zn k) / mLong e.β e.κ N))
    (hB : ∀ i k, e.Bik Cb N t (Zn i) (Zn k) / mLong e.β e.κ N ≤
      C * (AStarLong e.β e.κ N * e.Zstar N t (Zn i) (Zn k)))
    (hJ : ∀ i k, e.Jik Cb N t (Zn i) (Zn k) ≤
      C * (mLong e.β e.κ N / cutoffScale e.β N) * e.Bik Cb N t (Zn i) (Zn k))
    (hYr : ∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Zn i k‖ ≤ CY)
    (hYc : ∀ k, ∑ i ∈ Finset.univ.erase k, ‖e.Yik N t Zn i k‖ ≤ CY)
    (𝒢₀ : Finset (Fin N)) (h𝒢₀ : IsRowGoodLong e N t Zn σ 𝒢₀)
    (hcard : ((𝒢₀ᶜ.card : ℕ) : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N)
    (𝒢 : Finset (Fin N)) (h𝒢 : IsMaximalRowGood e N t Zn σ 𝒢) :
    let K := |CA| + |CY| + 1 + 4 * (C + 1) ^ 2
    ((𝒢ᶜ.card : ℕ) : ℝ) ≤ K * lScale N ^ σ * pLong e.β e.κ N ∧
      (∀ i ∈ 𝒢, e.weight N t Zn i = 1) ∧
      (∀ i, 0 < e.weight N t Zn i →
        ∑ j ∈ Finset.univ.erase i, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
            ‖e.gP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
          K * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
        ∑ j ∈ Finset.univ.erase i, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
            ‖e.hP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
          K * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
        ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ + e.qLab Cb N t Zn i ≤
          K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N) ∧
        e.Ji Cb N t Zn i ≤ K * lScale N ^ σ *
          (D0Long e.κ N * AStarLong e.β e.κ N * mLong e.β e.κ N ^ 2 / cutoffScale e.β N)) ∧
      (∀ k, ∑ i ∈ 𝒢.erase k, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
            ‖e.gP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖) ≤
          K * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
        ∑ i ∈ 𝒢.erase k, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
            ‖e.hP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖) ≤
          K * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
        ∑ i ∈ 𝒢.erase k, ‖e.Cik N t Zn i k‖ ≤
          K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)) := by
  intro K
  set τ := tauLong e.β e.κ N with hτdef
  set M := MLong e.β N with hMdef
  set D := D0Long e.κ N with hDdef
  set As := AStarLong e.β e.κ N with hAsdef
  set m := mLong e.β e.κ N with hmdef
  set ε := cutoffScale e.β N with hεdef
  set L' := lScale N ^ σ with hL'def
  have hD0 : 0 < D := by linarith
  have hL0 : 0 ≤ L' := by linarith
  have hCY : CY ≤ |CY| := le_abs_self CY
  have hCA0 : 0 ≤ |CA| := abs_nonneg CA
  have hCY0 : 0 ≤ |CY| := abs_nonneg CY
  obtain ⟨hK0, hK3, hK2, hKJ, hKc, hKA⟩ := active_consts C CA CY hC
  have hDM : 1 ≤ D * M := one_le_mul_of_one_le_of_one_le hD hM
  have hτDM : τ ≤ D * M := hτ1.trans hDM
  have hτ2 : τ ^ 2 ≤ D * τ * M := by
    calc τ ^ 2 = τ * τ := by ring
      _ ≤ τ * (D * M) := mul_le_mul_of_nonneg_left hτDM hτ.le
      _ = D * τ * M := by ring
  have hone : 1 ≤ L' * (D * As) :=
    one_le_mul_of_one_le_of_one_le hLσ (one_le_mul_of_one_le_of_one_le hD hAs)
  have hDAs : D * As ≤ L' * (D * As) := le_mul_of_one_le_left (by positivity) hLσ
  have e1 : τ * M * (2 * D) = 2 * (D * τ * M) := by ring
  have e2 : τ * M * D = D * τ * M := by ring
  have e3 : M * (2 * D) = 2 * (D * M) := by ring
  have e4 : M * D = D * M := by ring
  have hNcast : ∀ s : Finset (Fin N), (s.card : ℝ) ≤ N := fun s => by
    have := Finset.card_le_univ s
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hcardv : ∀ s : Finset (Fin N), ∀ v : ℝ, 0 ≤ v → (s.card : ℝ) * (v / N) ≤ v := by
    intro s v hv
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp [hv]
    · have hN : (0 : ℝ) < N := by exact_mod_cast h0
      calc (s.card : ℝ) * (v / N) ≤ N * (v / N) :=
            mul_le_mul_of_nonneg_right (hNcast s) (by positivity)
        _ = v := by field_simp
  -- `V ≥ H`, and `V ≥ Z^*` where `Z^* < 1`
  have hHV : ∀ i k, e.Hvis N t (Zn i) (Zn k) ≤ e.Vvis N t (Zn i) (Zn k) := fun i k => by
    unfold PairEnv.Vvis
    have := hZ i k
    have : 0 ≤ min 1 (e.Zstar N t (Zn i) (Zn k)) := le_min zero_le_one this
    linarith
  obtain ⟨-, h2, h3, -⟩ := h𝒢.1
  have hZV : ∀ k, ∀ i ∈ 𝒢.erase k, e.Zstar N t (Zn i) (Zn k) ≤ e.Vvis N t (Zn i) (Zn k) := by
    intro k i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have hi𝒢 : i ∈ 𝒢 := Finset.mem_of_mem_erase hi
    have hlt : e.Zstar N t (Zn i) (Zn k) < 1 := by
      by_contra hc
      exact (h3 i k hik (not_lt.1 hc)).1 hi𝒢
    unfold PairEnv.Vvis
    rw [min_eq_right hlt.le]
    linarith [hH i k]
  -- rows for `w_i > 0`
  have hrowH : ∀ i, 0 < e.weight N t Zn i →
      ∑ k ∈ Finset.univ.erase i, e.Hvis N t (Zn i) (Zn k) ≤ 2 * D ∧
      ∑ k ∈ Finset.univ.erase i, e.Zstar N t (Zn i) (Zn k) ≤ 2 * D := by
    intro i hw
    have hr := rowS_lt_of_weight_pos e hχ t Zn hD0 hw
    unfold PairEnv.rowS at hr
    constructor
    · refine le_trans (Finset.sum_le_sum fun k _ => ?_) hr.le
      linarith [hZ i k]
    · refine le_trans (Finset.sum_le_sum fun k _ => ?_) hr.le
      linarith [hH i k]
  have hBsum : ∀ (s : Finset (Fin N)) (i : Fin N), ∑ k ∈ s, e.Bik Cb N t (Zn i) (Zn k) / m ≤
      C * As * ∑ k ∈ s, e.Zstar N t (Zn i) (Zn k) := by
    intro s i
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (hB i k).trans (le_of_eq (by ring))
  refine ⟨?_, fun i hi => weight_eq_one_of_rowGood e hχ t Zn σ h𝒢.1 hD0 hi, fun i hw => ?_,
    fun k => ?_⟩
  · -- the count, by maximality
    have hle : 𝒢ᶜ.card ≤ 𝒢₀ᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl]
      exact Nat.sub_le_sub_left (h𝒢.2 𝒢₀ h𝒢₀) _
    have hle' : ((𝒢ᶜ.card : ℕ) : ℝ) ≤ ((𝒢₀ᶜ.card : ℕ) : ℝ) := by exact_mod_cast hle
    refine hle'.trans (hcard.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKA hL0) hp
  · obtain ⟨hHs, hZs⟩ := hrowH i hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := sum_le_of_pair (Finset.univ.erase i)
        (fun j => ‖e.gP N τ t (Zn i) (Zn j)‖ + ‖e.gP N τ t (Zn j) (Zn i)‖)
        (fun j => e.Hvis N t (Zn i) (Zn j)) (by positivity : 0 ≤ C * L')
        (by positivity : 0 ≤ τ * M) (fun j _ => hg i j) hHs
      have h2' := hcardv (Finset.univ.erase i) (τ ^ 2) (by positivity)
      calc _ ≤ C * L' * (τ * M * (2 * D) + ((Finset.univ.erase i).card : ℝ) * (τ ^ 2 / N)) := h1
        _ ≤ C * L' * (3 * (D * τ * M)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
        _ = (3 * C) * L' * (D * τ * M) := by ring
        _ ≤ K * L' * (D * τ * M) := by gcongr
    · have h1 := sum_le_of_pair (Finset.univ.erase i)
        (fun j => ‖e.hP N τ t (Zn i) (Zn j)‖ + ‖e.hP N τ t (Zn j) (Zn i)‖)
        (fun j => e.Hvis N t (Zn i) (Zn j)) (by positivity : 0 ≤ C * L')
        (by positivity : 0 ≤ M) (fun j _ => hh i j) hHs
      have h2' := hcardv (Finset.univ.erase i) τ hτ.le
      calc _ ≤ C * L' * (M * (2 * D) + ((Finset.univ.erase i).card : ℝ) * (τ / N)) := h1
        _ ≤ C * L' * (3 * (D * M)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
        _ = (3 * C) * L' * (D * M) := by ring
        _ ≤ K * L' * (D * M) := by gcongr
    · have hC1 : ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ ≤
          CY + C * ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k) / m := by
        calc ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ ≤
            ∑ k ∈ Finset.univ.erase i, (‖e.Yik N t Zn i k‖ +
              C * (e.Bik Cb N t (Zn i) (Zn k) / m)) :=
              Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans (by linarith [hA i k])
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ _ := by linarith [hYr i]
      have hq : e.qLab Cb N t Zn i = 1 + ∑ k ∈ Finset.univ.erase i,
          e.Bik Cb N t (Zn i) (Zn k) / m := by
        unfold PairEnv.qLab PairEnv.Bi AvgCtx.bRow
        rw [Finset.sum_div]
        rfl
      have hBs := (hBsum (Finset.univ.erase i) i).trans
        (mul_le_mul_of_nonneg_left hZs (by positivity))
      rw [hq]
      calc _ ≤ CY + C * (C * As * (2 * D)) + (1 + C * As * (2 * D)) := by
            have := mul_le_mul_of_nonneg_left hBs hC
            linarith
        _ = (CY + 1) + 2 * (C ^ 2 + C) * (D * As) := by ring
        _ ≤ (CY + 1) * (L' * (D * As)) + 2 * (C ^ 2 + C) * (L' * (D * As)) := by
            have hCY1 : 0 ≤ CY + 1 := by
              have := (Finset.sum_nonneg fun k _ => norm_nonneg (e.Yik N t Zn i k)).trans (hYr i)
              linarith
            have h2C : 0 ≤ 2 * (C ^ 2 + C) := by positivity
            exact add_le_add (le_mul_of_one_le_right hCY1 hone)
              (mul_le_mul_of_nonneg_left hDAs h2C)
        _ = (CY + 1 + 2 * (C ^ 2 + C)) * L' * (D * As) := by ring
        _ ≤ K * L' * (D * As) := by gcongr
    · have hJs : e.Ji Cb N t Zn i ≤ C * (m / ε) * m *
          ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k) / m := by
        unfold PairEnv.Ji AvgCtx.jRow
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => (hJ i k).trans (le_of_eq ?_)
        field_simp
      have hBs := (hBsum (Finset.univ.erase i) i).trans
        (mul_le_mul_of_nonneg_left hZs (by positivity))
      calc e.Ji Cb N t Zn i ≤ C * (m / ε) * m * (C * As * (2 * D)) :=
            hJs.trans (mul_le_mul_of_nonneg_left hBs (by positivity))
        _ = (2 * C ^ 2) * (D * As * m ^ 2 / ε) := by ring
        _ ≤ K * L' * (D * As * m ^ 2 / ε) := by
            have h0 : 0 ≤ D * As * m ^ 2 / ε := by positivity
            exact mul_le_mul_of_nonneg_right (hKJ.trans (le_mul_of_one_le_right hK0 hLσ)) h0
  · have hHk : ∑ i ∈ 𝒢.erase k, e.Hvis N t (Zn i) (Zn k) ≤ D :=
      (Finset.sum_le_sum fun i _ => hHV i k).trans (h2 k)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := sum_le_of_pair (𝒢.erase k)
        (fun i => ‖e.gP N τ t (Zn i) (Zn k)‖ + ‖e.gP N τ t (Zn k) (Zn i)‖)
        (fun i => e.Hvis N t (Zn i) (Zn k)) (by positivity : 0 ≤ C * L')
        (by positivity : 0 ≤ τ * M) (fun i _ => hg i k) hHk
      have h2' := hcardv (𝒢.erase k) (τ ^ 2) (by positivity)
      calc _ ≤ C * L' * (τ * M * D + ((𝒢.erase k).card : ℝ) * (τ ^ 2 / N)) := h1
        _ ≤ C * L' * (3 * (D * τ * M)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ D * τ * M := by positivity
            linarith
        _ = (3 * C) * L' * (D * τ * M) := by ring
        _ ≤ K * L' * (D * τ * M) := by gcongr
    · have h1 := sum_le_of_pair (𝒢.erase k)
        (fun i => ‖e.hP N τ t (Zn i) (Zn k)‖ + ‖e.hP N τ t (Zn k) (Zn i)‖)
        (fun i => e.Hvis N t (Zn i) (Zn k)) (by positivity : 0 ≤ C * L')
        (by positivity : 0 ≤ M) (fun i _ => hh i k) hHk
      have h2' := hcardv (𝒢.erase k) τ hτ.le
      calc _ ≤ C * L' * (M * D + ((𝒢.erase k).card : ℝ) * (τ / N)) := h1
        _ ≤ C * L' * (3 * (D * M)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ D * M := by positivity
            linarith
        _ = (3 * C) * L' * (D * M) := by ring
        _ ≤ K * L' * (D * M) := by gcongr
    · have hY : ∑ i ∈ 𝒢.erase k, ‖e.Yik N t Zn i k‖ ≤ CY :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase k (Finset.subset_univ 𝒢))
          fun i _ _ => norm_nonneg _).trans (hYc k)
      have hZk : ∑ i ∈ 𝒢.erase k, e.Zstar N t (Zn i) (Zn k) ≤ D :=
        (Finset.sum_le_sum (hZV k)).trans (h2 k)
      have hBk : ∑ i ∈ 𝒢.erase k, C * (e.Bik Cb N t (Zn i) (Zn k) / m) ≤ C * (C * As * D) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hC
        calc ∑ i ∈ 𝒢.erase k, e.Bik Cb N t (Zn i) (Zn k) / m ≤
            ∑ i ∈ 𝒢.erase k, C * As * e.Zstar N t (Zn i) (Zn k) :=
              Finset.sum_le_sum fun i _ => (hB i k).trans (le_of_eq (by ring))
          _ = C * As * ∑ i ∈ 𝒢.erase k, e.Zstar N t (Zn i) (Zn k) := by rw [Finset.mul_sum]
          _ ≤ C * As * D := mul_le_mul_of_nonneg_left hZk (by positivity)
      have hCY1 : 0 ≤ CY := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans hY
      calc ∑ i ∈ 𝒢.erase k, ‖e.Cik N t Zn i k‖ ≤
          ∑ i ∈ 𝒢.erase k, (‖e.Yik N t Zn i k‖ + C * (e.Bik Cb N t (Zn i) (Zn k) / m)) :=
            Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans (by linarith [hA i k])
        _ ≤ CY + C * (C * As * D) := by rw [Finset.sum_add_distrib]; linarith
        _ = CY + C ^ 2 * (D * As) := by ring
        _ ≤ CY * (L' * (D * As)) + C ^ 2 * (L' * (D * As)) :=
            add_le_add (le_mul_of_one_le_right hCY1 hone)
              (mul_le_mul_of_nonneg_left hDAs (sq_nonneg C))
        _ = (CY + C ^ 2) * L' * (D * As) := by ring
        _ ≤ K * L' * (D * As) := by gcongr

end CoulombCutoff
