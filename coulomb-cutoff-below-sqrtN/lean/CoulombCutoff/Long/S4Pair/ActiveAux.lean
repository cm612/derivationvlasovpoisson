module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S4Pair.ActivePairAux
public import CoulombCutoff.Long.S4Pair.YRowsAux
public import CoulombCutoff.Long.S4Pair.RowGoodAux

/-!
# rev3 §4.3: `eq:active` and the omitted set, decomposition (node B.4.8)

Decomposition of `active_and_omission_long` (rev3 L1209-1229), generalising rev4 `active_bound`
(A.S4.10) and `goodSet_exists` (A.S4.12).  All of `eq:active` is deterministic once three facts
hold; the sub-leaves are:
* `rowGood_exists_long` (probabilistic; proved here from `RowGoodAux.lean`): with parameter `A`
  on `eq:occ`, some row-good set `𝒢₀` (`IsRowGoodLong`) omits `≤ C_A L^σ p` labels (Lemma
  `delete` for `V` and for `H_D/b`, pairs with `Z^* ≥ 1` by `bad_pairs_count`);
* `Y_rows_long` (probabilistic; proved here from `YRowsAux.lean`): absolute row and column sums
  of `Y` are `O_A(1)` (L1102-1103, Bernstein since `p/(N m²) ≪ 1`);
* `active_pair_long` (deterministic, risk M): pairwise
  `|g^τ_{ij}| + |g^τ_{ji}| ≼ τ M H_{ij} + τ²/N`, `|h^τ_{ij}| + |h^τ_{ji}| ≼ M H_{ij} + τ/N`
  (`eq:cap`, `eq:visit`, `r_0 ≥ ε`; = rev4 `gP_tau_le_Hvisit`), `|A_{ik}| ≲ B_{ik}/m`
  (`shift_domination`), `B_{ik}/m ≲ A_* Z^*_{ik}` (L1185), `J_{ik} ≲ (m/ε) B_{ik}` (L1105), and
  `H, Z^* ≥ 0`.
Proved here: `rowGood_exists_long`, `Y_rows_long`, `pairFixedTimeShift_and` (generic: two
estimates independent of `c₁, C, A` and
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
  refine ⟨max CA₁ CA₂, max (max N₁ N₂) 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hN
  have h1 := HP f φ N Kε ob hS hN1 t ht
  have h2 := HQ f φ N Kε ob hS hN2 t ht
  unfold ParamExcLong at h1 h2 ⊢
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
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

/-- Sub-leaf of `active_and_omission_long` (rev3 L1209-1216, L1263-1269, L1420-1424; = rev4
`goodSet_exists`).  Proof: `𝒢₀ = (omitGood V D_0 ∩ omitGood (H_D/b) D_0) \ {i : ∃ k ≠ i,
Z^*_{ik} ≥ 1}` with `D_0 = N^{κ/168}` and `b = (|C| + 1) L^{σ/2} τ³ M ≥ H_{g^τ}`
(`hDg_bounds_long`).  `delete_lemma_symmetric` (B.2.7, `θ = κ/168`, `P_* = p ≥ N^θ`) applies to
`V ∈ [0, 2]` (symmetric; `N ∫ V(z, ·) ≼ N τ r_0² + 1/A_* ≤ 2` by `visit_long`, `Nτr0sq_eq_one`) and
to `H_D/b ∈ [0, 1]` (symmetric; `N ∫ H_D/b ≼ τ⁴/(τ³ M) ≤ 1`), each with probability
`e^{-c p log N} ≤ e^{-(A+2)p}` for `c log N ≥ A + 2`; `bad_pairs_count` (B.4.7) at `A + 2` bounds
the third set; `3 e^{-(A+2)p} ≤ e^{-Ap}`.  The four row conditions and the count are
`rowGood_of_delete`; measurability of `V`, `H_D` from `rowg_measurable_Vvis`,
`rowg_measurable_HDg`.  Differs from the paper: Lemma `delete` for `V` (not `V/2`) with threshold
`D_0` (not `D_0/4`). -/
theorem rowGood_exists_long : RowGoodExistsStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hκ0 : 0 < κ := hD.κ_mem.1
  obtain ⟨σ₀, hσ₀, cδ, Cδ, hcδ, hdel⟩ := delete_lemma_symmetric (κ / 168) (by positivity)
  obtain ⟨cbad, -, hbad⟩ := bad_pairs_count ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cv, Nv, hv⟩ := visit_long ω T β c C₀ κ χ W n fin ϕ Cg hD (42 * σ₀) (by positivity)
  obtain ⟨Ch2, Nh2, hh2⟩ := hDg_bounds_long ω T β c C₀ κ χ W n fin ϕ Cg hD (42 * σ₀)
    (by positivity)
  obtain ⟨NdV, hdelV⟩ := hdel (2 * |Cv| + 1)
  obtain ⟨NdH, hdelH⟩ := hdel (|Ch2| + 1)
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  refine ⟨1, one_pos, fun Cb _ σ hσ => ?_⟩
  obtain ⟨Cbad, hbad⟩ := hbad σ hσ
  obtain ⟨Ch1, Nh1, hh1⟩ := hDg_bounds_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2)
    (by positivity)
  obtain ⟨NL, hNL⟩ := eventually_le_lScale_rpow (|Ch1| + 1) (by positivity : (0 : ℝ) < σ / 2)
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAbad, Nbad, hbad⟩ := hbad (A + 2) (by linarith) C₁ C₂ hC₁
  refine ⟨2 * |Cδ| + |CAbad|, max (max (max Nv Nh2) (max NdV NdH))
    (max (max Nh1 NL) (max (max Nbad ⌈Real.exp ((A + 2) / cδ)⌉₊) 2)),
    fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNv, hNh2⟩, hNdV, hNdH⟩, ⟨hNh1, hNL'⟩, ⟨hNbad, hNlog⟩, -⟩ := hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  set μ := vlasovMeasure g t with hμ
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hN2
  obtain ⟨-, hpos, hint, -⟩ := hbt t htm
  have hprob : IsProbabilityMeasure μ :=
    vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
  -- scales
  set p := pLong β κ N with hp
  set τ := tauLong β κ N with hτ
  set M := MLong β N with hM
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hp1 : 1 ≤ p :=
    Real.one_le_rpow hL1 (by
      have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1])
  have hτ0 : 0 < τ := tauLong_pos' β κ hN1
  have hτ1 : τ ≤ 1 := pg_tau_le_one hD.β_mem hκ0 hN1
  have hM1 : 1 ≤ M := pg_one_le_MLong hD.β_mem.1 hN1
  have hθp : (N : ℝ) ^ (κ / 168) ≤ p := rowgood_rpow_le_pLong hD.β_mem hκ0 hN1
  have hθ : (N : ℝ) ^ (κ / 168) = D0Long κ N := (D0Long_eq_rpow κ N).symm
  have hNs0 : 0 ≤ (N : ℝ) ^ σ₀ := Real.rpow_nonneg hNpos.le _
  have hLσ1 : 1 ≤ lScale N ^ σ := Real.one_le_rpow hL1 hσ.le
  -- `V`: measurability, symmetry, range, rows
  have hVm : Measurable (Function.uncurry (e.Vvis N t)) :=
    rowgood_measurable_uncurry hN2 (fun t z z' => e.Vvis N t z z')
      (fun i k => rowg_measurable_Vvis e N hN2 hS.sol hS.char i k) t
  have hVrow : ∀ z, (N : ℝ) * ∫ z', e.Vvis N t z z' ∂μ ≤ (2 * |Cv| + 1) * (N : ℝ) ^ σ₀ := by
    obtain ⟨-, hvrow⟩ := hv f φ N Kε ob hS hNv t ht
    intro z
    refine rowgood_real_row_le hVm (fun z z' => (e.Vvis_mem hN1 t z z').1) (by positivity) z ?_
    have hVz : Measurable (e.Vvis N t z) := hVm.of_uncurry_left
    have hle : ∫⁻ z', ENNReal.ofReal (e.Vvis N t z z') ∂μ ≤ rowNormQ 1 μ (e.Vvis N t) := by
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_iSup (fun z => eLpNorm (fun z' => e.Vvis N t z z') 1 μ) z)
      rw [eLpNorm_one_eq_lintegral_eNorm hVz.aestronglyMeasurable]
      exact le_of_eq (lintegral_congr fun z' =>
        (Real.eNorm_eq_ofReal (e.Vvis_mem hN1 t z z').1).symm)
    calc ENNReal.ofReal N * ∫⁻ z', ENNReal.ofReal (e.Vvis N t z z') ∂μ
        ≤ ENNReal.ofReal N * rowNormQ 1 μ (e.Vvis N t) := mul_le_mul_right hle _
      _ ≤ _ := hvrow
      _ ≤ ENNReal.ofReal ((2 * |Cv| + 1) * (N : ℝ) ^ σ₀) := by
          refine ENNReal.ofReal_le_ofReal ?_
          obtain ⟨h1, hA1⟩ := Nτr0sq_eq_one β κ hN1 hκ0
          rw [h1, lScale_rpow_mul_42]
          have hAi : (AStarLong β κ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1
          have hAi0 : 0 ≤ (AStarLong β κ N)⁻¹ := by positivity
          have hy : 1 + (AStarLong β κ N)⁻¹ ≤ 2 := by linarith
          calc Cv * (N : ℝ) ^ σ₀ * (1 + (AStarLong β κ N)⁻¹)
              ≤ |Cv| * (N : ℝ) ^ σ₀ * (1 + (AStarLong β κ N)⁻¹) := by
                gcongr; exact le_abs_self _
            _ ≤ |Cv| * (N : ℝ) ^ σ₀ * 2 := by gcongr
            _ ≤ (2 * |Cv| + 1) * (N : ℝ) ^ σ₀ := by nlinarith [abs_nonneg Cv]
  have hdV := hdelV N hNdV μ hprob (e.Vvis N t) hVm (e.Vvis_comm N t)
    (fun z z' => e.Vvis_mem hN1 t z z') hVrow p hθp
  -- `H_D / b`
  obtain ⟨hHsup, -⟩ := hh1 f φ N Kε ob hS hNh1 t ht
  obtain ⟨-, hHrow⟩ := hh2 f φ N Kε ob hS hNh2 t ht
  set b : ℝ := (|Ch1| + 1) * lScale N ^ (σ / 2) * (τ ^ 3 * M) with hb
  have hLs : 1 ≤ lScale N ^ (σ / 2) := Real.one_le_rpow hL1 (by positivity)
  have hb0 : 0 < b := by positivity
  have hbτ : τ ^ 3 * M ≤ b := by
    have h1 : 1 ≤ (|Ch1| + 1) * lScale N ^ (σ / 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg Ch1]) hLs
    nlinarith [show 0 < τ ^ 3 * M by positivity]
  have hbne : ENNReal.ofReal b ≠ 0 := by simpa using hb0
  have hHb : ∀ y y', e.HDg N t y y' ≤ ENNReal.ofReal b := fun y y' =>
    (hHsup y y').trans (ENNReal.ofReal_le_ofReal (by
      show Ch1 * lScale N ^ (σ / 2) * (τ ^ 3 * M) ≤ (|Ch1| + 1) * lScale N ^ (σ / 2) * (τ ^ 3 * M)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (lScale_pos' hN1).le _)) (by positivity)
      exact (le_abs_self Ch1).trans (by linarith)))
  have hfin : ∀ y y', e.HDg N t y y' / ENNReal.ofReal b ≠ ⊤ := fun y y' =>
    ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hHb _ _)) hbne
  set H₂ : Phase → Phase → ℝ := fun y y' => (e.HDg N t y y' / ENNReal.ofReal b).toReal
    with hH₂
  have hHm : Measurable (Function.uncurry (e.HDg N t)) := by
    have h := rowgood_measurable_uncurry hN2 (fun t z z' => e.HDg N (clampT T t) z z')
      (fun i k => rowg_measurable_HDg hD hS i k) t
    rwa [clampT_of_mem ht] at h
  have hH₂m : Measurable (Function.uncurry H₂) := (hHm.div_const _).ennreal_toReal
  have hH₂sym : ∀ y y', H₂ y y' = H₂ y' y := fun y y' => by
    simp only [hH₂, e.HDg_comm N t y y']
  have hH₂mem : ∀ y y', 0 ≤ H₂ y y' ∧ H₂ y y' ≤ 2 := fun y y' => by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h1 : e.HDg N t y y' / ENNReal.ofReal b ≤ 1 :=
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hHb y y')
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    simp only [hH₂]
    rw [ENNReal.toReal_one] at h2
    linarith
  have hH₂row : ∀ z, (N : ℝ) * ∫ z', H₂ z z' ∂μ ≤ (|Ch2| + 1) * (N : ℝ) ^ σ₀ := by
    intro z
    refine rowgood_real_row_le hH₂m (fun y y' => (hH₂mem y y').1) (by positivity) z ?_
    have hrw : ∀ z', ENNReal.ofReal (H₂ z z') = e.HDg N t z z' * (ENNReal.ofReal b)⁻¹ := by
      intro z'
      simp only [hH₂]
      rw [ENNReal.ofReal_toReal (hfin z z'), div_eq_mul_inv]
    simp_rw [hrw]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hbne), ← mul_assoc]
    calc ENNReal.ofReal N * (∫⁻ z', e.HDg N t z z' ∂μ) * (ENNReal.ofReal b)⁻¹
        ≤ ENNReal.ofReal (Ch2 * lScale N ^ (42 * σ₀) * τ ^ 4) * (ENNReal.ofReal b)⁻¹ :=
          mul_le_mul_left (hHrow z) _
      _ = ENNReal.ofReal (Ch2 * lScale N ^ (42 * σ₀) * τ ^ 4 / b) := by
          rw [ENNReal.ofReal_div_of_pos hb0, div_eq_mul_inv]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [lScale_rpow_mul_42, div_le_iff₀ hb0]
          have hτ4 : τ ^ 4 ≤ b := by
            have : τ ^ 4 ≤ τ ^ 3 * M := by
              have := pow_le_pow_left₀ hτ0.le (hτ1.trans hM1) 1
              nlinarith [show 0 < τ ^ 3 by positivity]
            linarith
          have hX : 0 ≤ (N : ℝ) ^ σ₀ * τ ^ 4 := by positivity
          calc Ch2 * (N : ℝ) ^ σ₀ * τ ^ 4 = Ch2 * ((N : ℝ) ^ σ₀ * τ ^ 4) := by ring
            _ ≤ (|Ch2| + 1) * ((N : ℝ) ^ σ₀ * τ ^ 4) := by
                gcongr; linarith [le_abs_self Ch2]
            _ ≤ (|Ch2| + 1) * ((N : ℝ) ^ σ₀ * b) := by gcongr
            _ = (|Ch2| + 1) * (N : ℝ) ^ σ₀ * b := by ring
  have hdH := hdelH N hNdH μ hprob H₂ hH₂m hH₂sym hH₂mem hH₂row p hθp
  have hbad' := hbad f φ N Kε ob hS hNbad t ht
  -- `b D_0 ≤ D_0 L^σ τ³ M`
  have hbD : b * D0Long κ N ≤ D0Long κ N * (lScale N ^ σ * τ ^ 3 * M) := by
    have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg (lScale_pos' hN1).le _
    have hL2 : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
      rw [← Real.rpow_add (lScale_pos' hN1)]; ring_nf
    have h1 := hNL N hNL'
    have : b ≤ lScale N ^ σ * τ ^ 3 * M := by
      rw [hb, ← hL2]
      have : 0 ≤ lScale N ^ (σ / 2) * (τ ^ 3 * M) := by positivity
      nlinarith
    nlinarith
  -- the probability
  have hlog : A + 2 ≤ cδ * Real.log N := by
    have h1 : Real.exp ((A + 2) / cδ) ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast hNlog)
    have h2 := (Real.le_log_iff_exp_le hNpos).2 h1
    rwa [div_le_iff₀ hcδ, mul_comm] at h2
  have hdel_le : Real.exp (-(cδ * p * Real.log N)) ≤ Real.exp (-((A + 2) * p)) := by
    refine Real.exp_le_exp.2 ?_
    have : (A + 2) * p ≤ cδ * Real.log N * p := mul_le_mul_of_nonneg_right hlog (by linarith)
    linarith
  unfold ParamExcLong at hbad' ⊢
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hbad'
      (hdV.trans (ENNReal.ofReal_le_ofReal hdel_le))))
      (hdH.trans (ENNReal.ofReal_le_ofReal hdel_le))).trans ?_))
  · intro Z hZ
    obtain ⟨hocc, hZ⟩ := hZ
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcon
    have hcount : (((Finset.univ : Finset (Fin N)).filter
        (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k))).card : ℝ) ≤
          CAbad * lScale N ^ σ * p := by
      by_contra h
      exact hc1 ⟨hocc, h⟩
    have hc2' := not_not.1 hc2
    have hc3' := not_not.1 hc3
    obtain ⟨hcV, hV1, hV2⟩ := hc2'
    obtain ⟨hcH, hH1, -⟩ := hc3'
    obtain ⟨hrg, hcard⟩ := rowGood_of_delete e hN1 t Z σ
      (omitGood (e.Vvis N t) ((N : ℝ) ^ (κ / 168)) Z) (omitGood H₂ ((N : ℝ) ^ (κ / 168)) Z) hb0
      (fun i => (hV1 i).trans hθ.le) (fun i hi => (hV2 i hi).trans hθ.le) hHb
      (fun i => (hH1 i).trans hθ.le) hbD
    apply hZ
    refine ⟨_, hrg, ?_⟩
    have hcard' := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at hcard'
    refine hcard'.trans ?_
    have hp0 : 0 ≤ p := by linarith
    have h1 : Cδ * p ≤ |Cδ| * lScale N ^ σ * p := by
      have : Cδ ≤ |Cδ| * lScale N ^ σ :=
        (le_abs_self Cδ).trans (le_mul_of_one_le_right (abs_nonneg _) hLσ1)
      exact mul_le_mul_of_nonneg_right this hp0
    have h2 : CAbad * lScale N ^ σ * p ≤ |CAbad| * lScale N ^ σ * p := by
      gcongr; exact le_abs_self _
    linarith
  · have e0 := Real.exp_pos (-((A + 2) * p))
    rw [← ENNReal.ofReal_add e0.le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-((A + 2) * p)) = Real.exp (-(A * p)) * Real.exp (-(2 * p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : 3 * Real.exp (-(2 * p)) ≤ 1 := by
      have h3 : 3 ≤ Real.exp (2 * p) := by
        have := Real.add_one_le_exp (2 * p); linarith
      rw [Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h3
    have := Real.exp_pos (-(A * p))
    nlinarith

/-- Absolute row and column sums of `Y_{ik}` are `O_A(1)` with parameter `A` on `eq:occ`
(rev3 L1102-1103). -/
def YRowsStatement : Prop :=
  PairFixedTimeShift fun N _ _ _ _ _ CA e t Zn =>
    (∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Zn i k‖ ≤ CA) ∧
    (∀ k, ∑ i ∈ Finset.univ.erase k, ‖e.Yik N t Zn i k‖ ≤ CA)

/-- Sub-leaf of `active_and_omission_long` (rev3 L1102-1103).  Proof:
`‖Y_{ik}‖ ≤ N⁻¹ |K_ε - K^m|(x_i - x_k) + |E_t(x_i)|/(N - 1)` (`PairEnv.Yik_norm_le`);
`|E_t| ≤ C_E` (`vp_bounds_long`); `|K_ε - K^m| ≤ min(|x|^{-2}, m^{-2})` (`yrows_kdiff_le`), so
the summand has mean `≤ (4π R + 1)/N` (`yrows_mean_le`, `yrows_spatial_le`) and supremum
`≤ 1/(N m²)`; absolute row Bernstein (`yrows_bernstein_union`, rev3 L804-809) at `s = (A+1) p`
for the rows and the columns gives sums `≤ 2(4π R + 1 + A + 1) + C_E`, since `p ≤ N m²`
(`yrows_p_le`), outside probability `2N e^{-(A+1)p} ≤ e^{-Ap}` (`yrows_two_mul_le_exp`). -/
theorem Y_rows_long : YRowsStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨R, hR0, hR⟩ := yrows_spatial_le ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨CE, α, hVB⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨N₁, hN₁⟩ := yrows_two_mul_le_exp hD.β_mem hD.κ_mem.1.le
  refine ⟨1, one_pos, fun Cb _ σ _ => ⟨0, fun A hA C₁ C₂ _ => ?_⟩⟩
  set M₀ : ℝ := 4 * Real.pi * R + 1 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨2 * (M₀ + (A + 1)) + |CE|, max N₁ 2, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN1' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set μ := vlasovMeasure g t with hμ
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hN2
  obtain ⟨hC2, hpos, hint, -⟩ := hbt t htm
  have hprob : IsProbabilityMeasure μ :=
    vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
  have hgm : Measurable (g t) := hC2.continuous.measurable
  have hE : ∀ x, ‖selfField ω f t x‖ ≤ |CE| := fun x =>
    ((hVB f hS.sol hS.init φ hS.char).field_le t htm x).trans (le_abs_self _)
  set m := mLong β κ N with hm
  have hm0 : 0 < m := mLong_pos' β κ hN1
  have hεm : cutoffScale β N ≤ m := cutoffScale_le_mLong hD.β_mem hD.κ_mem hN1
  have hχ := hD.profile
  set p := pLong β κ N with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (lScale_pos' hN1).le _
  have hpm : p ≤ N * m ^ 2 := yrows_p_le hD.β_mem hD.κ_mem hN1
  set G : Pos → ℝ := fun y => ‖Kε y - kernelCut χ Kε m y‖ with hG
  have hKc := hS.kernel.continuous
  have hKcut : Continuous (kernelCut χ Kε m) :=
    (hχ.contDiff.continuous.comp (continuous_norm.div_const m)).smul hKc
  have hGc : Continuous G := (hKc.sub hKcut).norm
  have hGb := fun y => yrows_kdiff_le hD.ω_mem hS.kernel hχ hm0 hεm y
  -- Bernstein for a row kernel `N⁻¹ K(x - x')`
  set b : ℝ := (N : ℝ)⁻¹ * (m ^ 2)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  set s : ℝ := (A + 1) * p with hs
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) hp0
  have hthr : 2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) ≤ 2 * (M₀ + (A + 1)) := by
    have h1 : ((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) ≤ M₀ := by
      rw [Nat.cast_sub hN1, Nat.cast_one, ← mul_assoc, sub_mul, mul_inv_cancel₀ hNpos.ne',
        one_mul]
      have : 0 ≤ (N : ℝ)⁻¹ * M₀ := by positivity
      linarith
    have h2 : s * b ≤ A + 1 := by
      rw [hs, hb]
      have hNm : 0 < (N : ℝ) * m ^ 2 := by positivity
      calc (A + 1) * p * ((N : ℝ)⁻¹ * (m ^ 2)⁻¹) = (A + 1) * (p / (N * m ^ 2)) := by
            field_simp
        _ ≤ (A + 1) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [div_le_one hNm]; exact hpm
        _ = A + 1 := mul_one _
    linarith
  have hrowB : ∀ K : Pos → ℝ, Continuous K → (∀ y, 0 ≤ K y) →
      (∀ y, K y ≤ ‖y‖ ^ (-(2 : ℝ))) → (∀ y, K y ≤ (m ^ 2)⁻¹) →
      Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ i, 2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) ≤
          ∑ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * K ((Z i).1 - (Z j).1)} ≤
        ENNReal.ofReal (N * Real.exp (-s)) := by
    intro K hKc' hK0 hK2 hKm
    refine yrows_bernstein_union (fun z z' => (N : ℝ)⁻¹ * K (z.1 - z'.1)) hb0 ?_ ?_ ?_ hs0
    · exact (continuous_const.mul (hKc'.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)))).measurable
    · intro z z'
      exact ⟨by have := hK0 (z.1 - z'.1); positivity,
        mul_le_mul_of_nonneg_left (hKm _) (by positivity)⟩
    · intro z
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (yrows_mean_le hgm hR0 (hR f φ N Kε ob hS t ht) hprob hKc'.measurable hK0 hK2 z.1)
        (by positivity)
  have hE1 := hrowB G hGc (fun y => norm_nonneg _) (fun y => (hGb y).1) (fun y => (hGb y).2)
  have hE2 := hrowB (fun y => G (-y)) (hGc.comp continuous_neg) (fun y => norm_nonneg _)
    (fun y => by have := (hGb (-y)).1; rwa [norm_neg] at this) (fun y => (hGb (-y)).2)
  -- the deterministic consequence
  have hcard : ∀ i : Fin N, (((Finset.univ.erase i).card : ℕ) : ℝ) * ((N : ℝ) - 1)⁻¹ = 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN1, Nat.cast_one]
    exact mul_inv_cancel₀ (by linarith)
  have hYle : ∀ (Z : Config N) (i k : Fin N),
      ‖(⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ : PairEnv).Yik N t Z i k‖ ≤
        (N : ℝ)⁻¹ * G ((Z i).1 - (Z k).1) + ((N : ℝ) - 1)⁻¹ * |CE| := by
    intro Z i k
    refine ((⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ : PairEnv).Yik_norm_le hN2 t Z i k).trans ?_
    have hN1r : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE _) hN1r)
  set E1 : Set (Config N) := {Z | ∃ i, 2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) ≤
      ∑ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * G ((Z i).1 - (Z j).1)} with hE1def
  set E2 : Set (Config N) := {Z | ∃ i, 2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) ≤
      ∑ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * G (-((Z i).1 - (Z j).1))} with hE2def
  have key : Measure.pi (fun _ : Fin N => μ) (E1 ∪ E2) ≤
      ENNReal.ofReal (Real.exp (-(A * p))) := by
    refine (measure_union_le _ _).trans ((add_le_add hE1 hE2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2N := hN₁ N hN1'
    have e1 : Real.exp (-s) = Real.exp (-(A * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]; congr 1; rw [hs]; ring
    have e2 : 2 * (N : ℝ) * Real.exp (-p) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h2N
    rw [e1]
    have := Real.exp_pos (-(A * p))
    nlinarith
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) key
  intro Z hZ
  obtain ⟨-, hZ⟩ := hZ
  by_contra hcon
  have hc1 : ∀ i, ∑ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * G ((Z i).1 - (Z j).1) <
      2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) :=
    fun i => not_le.1 fun h => hcon (Or.inl ⟨i, h⟩)
  have hc2 : ∀ i, ∑ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * G (-((Z i).1 - (Z j).1)) <
      2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) :=
    fun i => not_le.1 fun h => hcon (Or.inr ⟨i, h⟩)
  apply hZ
  constructor
  · intro i
    calc ∑ k ∈ Finset.univ.erase i, ‖(⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ : PairEnv).Yik N t Z i k‖
        ≤ ∑ k ∈ Finset.univ.erase i, ((N : ℝ)⁻¹ * G ((Z i).1 - (Z k).1) +
            ((N : ℝ) - 1)⁻¹ * |CE|) := Finset.sum_le_sum fun k _ => hYle Z i k
      _ = ∑ k ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * G ((Z i).1 - (Z k).1) + |CE| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard i,
            one_mul]
      _ ≤ 2 * (M₀ + (A + 1)) + |CE| := by linarith [hc1 i, hthr]
  · intro k
    calc ∑ i ∈ Finset.univ.erase k, ‖(⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ : PairEnv).Yik N t Z i k‖
        ≤ ∑ i ∈ Finset.univ.erase k, ((N : ℝ)⁻¹ * G (-((Z k).1 - (Z i).1)) +
            ((N : ℝ) - 1)⁻¹ * |CE|) := Finset.sum_le_sum fun i _ => by
          rw [neg_sub]; exact hYle Z i k
      _ = ∑ i ∈ Finset.univ.erase k, (N : ℝ)⁻¹ * G (-((Z k).1 - (Z i).1)) + |CE| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard k,
            one_mul]
      _ ≤ 2 * (M₀ + (A + 1)) + |CE| := by linarith [hc2 k, hthr]

/-- Deterministic pairwise bounds for `eq:active` (rev3 L1185, L1219-1224, L1105). -/
def ActivePairStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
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
    fun f φ N Kε ob hS hN t ht z z' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, hN5, hN6⟩ := hN
  have hc1 : c1 ≤ C := by simp [hC]
  have hc2 : c2 ≤ C := by simp [hC]
  have hc3 : c3 ≤ C := by simp [hC]
  have hc4 : c4 ≤ C := by simp [hC]
  have hc5 : c5 ≤ C := by simp [hC]
  have hc6 : c6 ≤ C := by simp [hC]
  exact ⟨(h1 f φ N Kε ob hS hN1 t ht z z' C hc1).1,
    (h1 f φ N Kε ob hS hN1 t ht z z' C hc1).2,
    h2 f φ N Kε ob hS hN2 t ht z z' C hc2, h3 f φ N Kε ob hS hN3 t ht z z' C hc3,
    h4 f φ N Kε ob hS hN4 t ht z z' C hc4, h5 f φ N Kε ob hS hN5 t ht z z' C hc5,
    h6 f φ N Kε ob hS hN6 t ht z z' C hc6⟩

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
