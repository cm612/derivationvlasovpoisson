module

public import CoulombCutoff.Long.S4Pair.FixedCoreDet
public import CoulombCutoff.Long.S4Pair.FixedCoreOrig
public import CoulombCutoff.Long.S4Pair.FixedCoreNew

/-!
# The fixed-time clause of Proposition 5 (`eq:fixed`, node B.2.1): assembly

Proves the body of `FixedTimeCoreStatement` (rev3 `eq:fixed`, L668-676, L1073-1446; node B.2.1)
from the four steps of its docstring:
(a) the good set in the original variables (`fixedCore_origGood`, `Long/S4Pair/FixedCoreOrig`);
(b) the good set in the new variables (`fixedCore_newGood`, `Long/S4Pair/FixedCoreNew`);
(c) the deterministic step (`fixedCore_not_bad`, from `Long/S4Pair/FixedCoreDet`);
(d) the transfer through the change of variables (`transfer_through_change`, B.3.10, `δ = 1/2`,
parameter `2A + 3` in the new variables) and the union bound.

* `fixedCore_Cb`: a constant `Cb` of `B, J` for which both `hShift_dominated` (B.3.9) and
  `shift_domination` (B.3.3) hold (the maximum of the two constants; `B, J` increase with it);
* `fixedCore_numerics`: the inequalities between the scales used for `N ≥ N₀`;
* `fixedCore_not_bad`: a configuration that is good in both variables is not exceptional;
* `fixedCore_main`: the body of `FixedTimeCoreStatement`.

Differs from the paper: none in substance (the constants are made explicit: `σ ≤ c/8`,
`c₁' = c/4`, `C = 5 CU + 1`, `c` the `≪` exponent of the pieces of §4, `CU` the constant of
`eq:pairtotal`).

Main declarations: `fixedCore_Cb`, `fixedCore_numerics`, `fixedCore_not_bad`, `fixedCore_main`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### The constant `Cb` -/

/-- `B_{ik}` increases with its constant (`ε, m ≥ 0`). -/
theorem AvgCtx.bPair_mono_fixedCore (c : AvgCtx) {Cb Cb' ε : ℝ} (h : Cb ≤ Cb') (hε : 0 ≤ ε)
    (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    c.bPair Cb ε N m t z z' ≤ c.bPair Cb' ε N m t z z' := by
  unfold AvgCtx.bPair
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) ?_
  refine intervalIntegral.integral_nonneg hm fun s _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (add_nonneg hε (norm_nonneg _)) _
  · exact le_refl _

/-- `J_{ik}` increases with its constant (`ε, m ≥ 0`). -/
theorem AvgCtx.jPair_mono_fixedCore (c : AvgCtx) {Cb Cb' ε : ℝ} (h : Cb ≤ Cb') (hε : 0 ≤ ε)
    (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    c.jPair Cb ε N m t z z' ≤ c.jPair Cb' ε N m t z z' := by
  unfold AvgCtx.jPair
  refine mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hm) (Nat.cast_nonneg _)) ?_
  refine intervalIntegral.integral_nonneg hm fun s _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (add_nonneg hε (norm_nonneg _)) _
  · exact le_refl _

/-- `J_{ik} ≥ 0` (`C, ε, m ≥ 0`). -/
theorem AvgCtx.jPair_nonneg_fixedCore (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε)
    (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.jPair Cb ε N m t z z' := by
  have h := c.jPair_mono_fixedCore hCb hε N hm t z z'
  have h0 : c.jPair 0 ε N m t z z' = 0 := by unfold AvgCtx.jPair; simp
  linarith

/-- `0 ≤ ε = N^{-β}`. -/
theorem fixedCore_cutoffScale_nonneg (β : ℝ) (N : ℕ) : 0 ≤ cutoffScale β N := by
  unfold cutoffScale; positivity

/-- `0 ≤ m = L^{-e}`. -/
theorem fixedCore_mLong_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ mLong β κ N := by
  unfold mLong lScale; positivity

/-- **The constant `Cb`** (B.3.3, B.3.9; B.2.1): one constant of `B, J` for which `|h| ≤ b̂` with
`b̂ = C_Λ L^σ (B + J)` (`hShift_dominated`) and the domination `|d_{ik}| ≤ B_{ik}`,
`|∇_v d_{ik}| ≤ J_{ik}` in either variable (`shift_domination`) both hold: the maximum of the two
constants, `B, J` being increasing in it, with `C_Λ` replaced by `|C_Λ|`. -/
theorem fixedCore_Cb :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ Cb : ℝ, 0 < Cb ∧
    (∀ σ : ℝ, 0 < σ → ∃ CΛ : ℝ, ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
      ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ z y : Phase,
        |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
          bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t z y) ∧
    (∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
      LongSolution ω T β c fin f φ → ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos,
      IsCutoffKernel ω (cutoffScale β N) C₀ Kε → ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
        ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t z z'‖ ≤
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPair Cb (cutoffScale β N) N
            (mLong β κ N) t z z' ∧
        ‖fderiv ℝ (fun v : Pos => (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N
            (mLong β κ N) t (z.1, v) z') z.2‖ ≤
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPair Cb (cutoffScale β N) N
            (mLong β κ N) t z z' ∧
        ‖fderiv ℝ (fun v : Pos => (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N
            (mLong β κ N) t z (z'.1, v)) z'.2‖ ≤
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPair Cb (cutoffScale β N) N
            (mLong β κ N) t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Cbh, hCbh, Hh⟩ := hShift_dominated ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  obtain ⟨Cbd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  refine ⟨max Cbh Cbd, lt_max_of_lt_left hCbh, fun σ hσ => ?_, ⟨Nd, ?_⟩⟩
  · obtain ⟨CΛ, NΛ, HΛ⟩ := Hh σ hσ
    refine ⟨|CΛ|, NΛ, fun f φ hLS N hN Kε hK t ht z y => ?_⟩
    have h := HΛ f φ hLS N hN Kε hK t ht z y
    set c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
    have hε := fixedCore_cutoffScale_nonneg β N
    have hm := fixedCore_mLong_nonneg β κ N
    have hB0 : 0 ≤ c'.bPair Cbh (cutoffScale β N) N (mLong β κ N) t z y :=
      c'.bPair_nonneg_fixedCore hCbh.le hε N hm t z y
    have hJ0 : 0 ≤ c'.jPair Cbh (cutoffScale β N) N (mLong β κ N) t z y :=
      c'.jPair_nonneg_fixedCore hCbh.le hε N hm t z y
    have hL : 0 ≤ lScale N ^ σ := by unfold lScale; positivity
    refine h.trans ?_
    unfold bHat
    calc CΛ * lScale N ^ σ * (c'.bPair Cbh (cutoffScale β N) N (mLong β κ N) t z y +
          c'.jPair Cbh (cutoffScale β N) N (mLong β κ N) t z y)
        ≤ |CΛ| * lScale N ^ σ * (c'.bPair Cbh (cutoffScale β N) N (mLong β κ N) t z y +
          c'.jPair Cbh (cutoffScale β N) N (mLong β κ N) t z y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL)
            (add_nonneg hB0 hJ0)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg (abs_nonneg _) hL)
          · exact c'.bPair_mono_fixedCore (le_max_left _ _) hε N hm t z y
          · exact c'.jPair_mono_fixedCore (le_max_left _ _) hε N hm t z y
  · intro f φ hLS N hN Kε hK t ht z z'
    obtain ⟨h1, h2, h3⟩ := Hd f φ hLS N hN Kε hK t ht z z'
    set c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
    have hε := fixedCore_cutoffScale_nonneg β N
    have hm := fixedCore_mLong_nonneg β κ N
    have hB := c'.bPair_mono_fixedCore (le_max_right Cbh Cbd) hε N hm t z z'
    have hJ := c'.jPair_mono_fixedCore (le_max_right Cbh Cbd) hε N hm t z z'
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ mLong β κ N * ‖c'.aPair Kε N (mLong β κ N) t z z'‖ :=
        mul_nonneg hm (norm_nonneg _)
      linarith
    · have : 0 ≤ mLong β κ N *
          ‖fderiv ℝ (fun x : Pos => c'.dPair Kε N (mLong β κ N) t (x, z.2) z') z.1‖ :=
        mul_nonneg hm (norm_nonneg _)
      linarith
    · have : 0 ≤ mLong β κ N *
          ‖fderiv ℝ (fun x : Pos => c'.dPair Kε N (mLong β κ N) t z (x, z'.2)) z'.1‖ :=
        mul_nonneg hm (norm_nonneg _)
      linarith

/-! ### Numerics -/

/-- `L = N^{1/42} → ∞`. -/
theorem fixedCore_tendsto_lScale : Tendsto (fun N : ℕ => lScale N) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp tendsto_natCast_atTop_atTop

/-- `K₀ L^{-y} ≤ δ` for large `N` (`y, δ > 0`). -/
theorem fixedCore_eventually_lScale_small {y : ℝ} (hy : 0 < y) (K' δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, K' * lScale N ^ (-y) ≤ δ := by
  have h := ((tendsto_rpow_neg_atTop hy).comp fixedCore_tendsto_lScale).const_mul K'
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds hδ)

/-- `K₀ N^{-y} ≤ δ` for large `N` (`y, δ > 0`). -/
theorem fixedCore_eventually_nat_small {y : ℝ} (hy : 0 < y) (K' δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, K' * (N : ℝ) ^ (-y) ≤ δ := by
  have h := ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).const_mul K'
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds hδ)

/-- `L = N^{1/42} ≤ N` for `N ≥ 1`. -/
theorem fixedCore_lScale_le_self {N : ℕ} (hN : 1 ≤ N) : lScale N ≤ N := by
  unfold lScale
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (N : ℝ) ^ (1 / 42 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = N := Real.rpow_one _

/-- `x^y ≤ x` for `x ≥ 1`, `y ≤ 1`. -/
theorem fixedCore_rpow_le_self {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 1) : x ^ y ≤ x := by
  calc x ^ y ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hy
    _ = x := Real.rpow_one _

/-- `M = (N ε²)⁻¹ ≤ N` for `ε = N^{-β}`, `β ≤ 14/25 < 1`. -/
theorem fixedCore_MLong_le {β : ℝ} (hβ : β ∈ Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 1 ≤ N) :
    MLong β N ≤ N := by
  unfold MLong cutoffScale
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hε : 0 < (N : ℝ) ^ (-β) := Real.rpow_pos_of_pos h0 _
  have key : 1 ≤ (N : ℝ) * ((N : ℝ) * ((N : ℝ) ^ (-β)) ^ 2) := by
    have e1 : (N : ℝ) * ((N : ℝ) * ((N : ℝ) ^ (-β)) ^ 2) = ((N : ℝ) * (N : ℝ) ^ (-β)) ^ 2 := by ring
    have e2 : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
      rw [Real.rpow_sub h0, Real.rpow_one, Real.rpow_neg h0.le]; field_simp
    rw [e1, e2]
    have : 1 ≤ (N : ℝ) ^ (1 - β) := Real.one_le_rpow h1 (by linarith [hβ.2])
    nlinarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

/-- **The scale inequalities for `N ≥ N₀`** (B.2.1): for `β ∈ [1/2, 14/25]`, `κ ∈ (0, 10^{-5})`,
`0 < σ ≤ min(c/8, 1/2)` and `K ≥ 0`, for `N` large: `2 e^{-p} ≤ 1`,
`(2K + K L^σ K) L^{-c} ≤ L^{-c/4}`, and the error of `abs_taylorRHS_sub_DP0Expand_le` is `≤ p`.
(`L = N^{1/42} → ∞`, `p = L^a ≥ 1`, `L^{-c}, L^{2σ - c}, L^{-κ/4} → 0`, and
`N^{-19} L^{2σ} D_0² M A_* (τ + m) ≤ 2 N^{-15}`.) -/
theorem fixedCore_numerics {β κ : ℝ} (hβ : β ∈ Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 100000)) {σ c K : ℝ} (hσ : 0 < σ) (hσc : σ ≤ c / 8)
    (hσ1 : σ ≤ 1 / 2) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 ≤ N ∧ 2 * Real.exp (-pLong β κ N) ≤ 1 ∧
      (2 * K + K * lScale N ^ σ * K) * lScale N ^ (-c) ≤ lScale N ^ (-(c / 4)) ∧
      6 * K * lScale N ^ (-c) * pLong β κ N +
          K * lScale N ^ σ * pLong β κ N * (K * lScale N ^ σ * lScale N ^ (-c)) +
          54 * (pLong β κ N * lScale N ^ (-(κ / 4)) + (N : ℝ) ^ (-(20 : ℝ)) *
            ((N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long κ N ^ 2 * MLong β N *
              AStarLong β κ N * (tauLong β κ N + mLong β κ N)))) ≤ pLong β κ N := by
  have hc : 0 < c := by linarith
  have hy0 : 0 ≤ yExp β := by unfold yExp; linarith [hβ.1]
  have hy1 : yExp β ≤ 252 / 100 := by unfold yExp; linarith [hβ.2]
  have haS : 0 ≤ aStar β := by unfold aStar; positivity
  have ha0 : 0 ≤ aZero β := le_trans haS (le_max_left _ _)
  have ha : 0 ≤ aExp β κ := by unfold aExp; linarith [hκ.1]
  have hγ : 0 ≤ gammaExp β κ := by unfold gammaExp; linarith [hκ.1]
  have he0 : 0 ≤ eZero β := le_trans (by linarith) (le_max_right _ _)
  have he : 0 ≤ eExp β κ := by unfold eExp; linarith [hκ.1]
  have hAs0 : 0 ≤ max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ := by
    linarith [le_max_left 0 (9 * yExp β / 10 - 21 / 10), hκ.1]
  have hAs1 : max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ ≤ 1 := by
    have : max 0 (9 * yExp β / 10 - 21 / 10) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    linarith [hκ.2]
  have E1 := Filter.eventually_ge_atTop 2
  have E2 := fixedCore_eventually_lScale_small (y := 3 * c / 4) (by positivity) (2 * K) (1 / 2)
    (by norm_num)
  have E3 := fixedCore_eventually_lScale_small (y := 5 * c / 8) (by positivity) (K * K) (1 / 2)
    (by norm_num)
  have E4 := fixedCore_eventually_lScale_small (y := c) hc (6 * K) (1 / 4) (by norm_num)
  have E5 := fixedCore_eventually_lScale_small (y := 3 * c / 4) (by positivity) (K * K) (1 / 4)
    (by norm_num)
  have E6 := fixedCore_eventually_lScale_small (y := κ / 4) (by linarith [hκ.1]) 54 (1 / 4)
    (by norm_num)
  have E7 := fixedCore_eventually_nat_small (y := 13) (by norm_num) (108 * (K * K)) (1 / 4)
    (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((((((E1.and E2).and E3).and E4).and E5).and E6).and E7)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ lScale N := fixedCore_one_le_lScale hN1
  have hL0 : 0 < lScale N := by linarith
  have hp1 : 1 ≤ pLong β κ N := Real.one_le_rpow hL1 ha
  refine ⟨h1, ?_, ?_, ?_⟩
  · have : Real.exp (-pLong β κ N) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
    have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-1)]
  · -- (2K + K L^σ K) L^{-c} ≤ L^{-c/4}
    have hq : 0 < lScale N ^ (-(c / 4)) := Real.rpow_pos_of_pos hL0 _
    have s1 : lScale N ^ (-c) = lScale N ^ (-(c / 4)) * lScale N ^ (-(3 * c / 4)) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have s2 : lScale N ^ σ * lScale N ^ (-c) =
        lScale N ^ (-(c / 4)) * lScale N ^ (σ - 3 * c / 4) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
    have s3 : lScale N ^ (σ - 3 * c / 4) ≤ lScale N ^ (-(5 * c / 8)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have s4 : K * K * lScale N ^ (σ - 3 * c / 4) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left s3 (mul_nonneg hK hK)).trans h3
    calc (2 * K + K * lScale N ^ σ * K) * lScale N ^ (-c)
        = 2 * K * lScale N ^ (-c) + K * K * (lScale N ^ σ * lScale N ^ (-c)) := by ring
      _ = 2 * K * (lScale N ^ (-(c / 4)) * lScale N ^ (-(3 * c / 4))) +
            K * K * (lScale N ^ (-(c / 4)) * lScale N ^ (σ - 3 * c / 4)) := by rw [s2, s1]
      _ = lScale N ^ (-(c / 4)) * (2 * K * lScale N ^ (-(3 * c / 4)) +
            K * K * lScale N ^ (σ - 3 * c / 4)) := by ring
      _ ≤ lScale N ^ (-(c / 4)) * 1 := by gcongr; linarith
      _ = _ := mul_one _
  · have hp0 : 0 ≤ pLong β κ N := by linarith
    -- the second term
    have hL2 : lScale N ^ σ * lScale N ^ σ * lScale N ^ (-c) ≤ lScale N ^ (-(3 * c / 4)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hT2 : K * lScale N ^ σ * pLong β κ N * (K * lScale N ^ σ * lScale N ^ (-c)) ≤
        pLong β κ N / 4 := by
      have e1 : K * lScale N ^ σ * pLong β κ N * (K * lScale N ^ σ * lScale N ^ (-c)) =
          K * K * (lScale N ^ σ * lScale N ^ σ * lScale N ^ (-c)) * pLong β κ N := by ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hK hK)
      nlinarith
    have hT1 : 6 * K * lScale N ^ (-c) * pLong β κ N ≤ pLong β κ N / 4 := by nlinarith
    have hT3 : 54 * (pLong β κ N * lScale N ^ (-(κ / 4))) ≤ pLong β κ N / 4 := by nlinarith
    -- the colour term
    have hLN := fixedCore_lScale_le_self hN1
    have hLσ : lScale N ^ σ ≤ N := (fixedCore_rpow_le_self hL1 (by linarith)).trans hLN
    have hLσ0 : 0 ≤ lScale N ^ σ := (Real.rpow_pos_of_pos hL0 _).le
    have hD0 : D0Long κ N ≤ N :=
      (fixedCore_rpow_le_self hL1 (by linarith [hκ.2])).trans hLN
    have hD00 : 0 ≤ D0Long κ N := (Real.rpow_pos_of_pos hL0 _).le
    have hMN := fixedCore_MLong_le hβ hN1
    have hM0 : 0 ≤ MLong β N := by
      unfold MLong cutoffScale; positivity
    have hAN : AStarLong β κ N ≤ N := (fixedCore_rpow_le_self hL1 hAs1).trans hLN
    have hA0 : 0 ≤ AStarLong β κ N := (Real.rpow_pos_of_pos hL0 _).le
    have hτ1 : tauLong β κ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hτ0 : 0 ≤ tauLong β κ N := (Real.rpow_pos_of_pos hL0 _).le
    have hm1 : mLong β κ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hm0 : 0 ≤ mLong β κ N := (Real.rpow_pos_of_pos hL0 _).le
    have hX : (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long κ N ^ 2 * MLong β N *
        AStarLong β κ N * (tauLong β κ N + mLong β κ N)) ≤ 2 * (K * K) * (N : ℝ) ^ (7 : ℕ) := by
      have a1 : (K * lScale N ^ σ) ^ 2 ≤ K * K * (N : ℝ) ^ 2 := by
        rw [mul_pow, sq K]; gcongr
      have a2 : D0Long κ N ^ 2 * MLong β N * AStarLong β κ N * (tauLong β κ N + mLong β κ N) ≤
          (N : ℝ) ^ 2 * N * N * 2 := by
        gcongr; linarith
      calc (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long κ N ^ 2 * MLong β N *
            AStarLong β κ N * (tauLong β κ N + mLong β κ N))
          ≤ (N : ℝ) * (K * K * (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * N * N * 2) := by
            gcongr
        _ = 2 * (K * K) * (N : ℝ) ^ (7 : ℕ) := by ring
    have hNpow : (N : ℝ) ^ (-(20 : ℝ)) * (N : ℝ) ^ (7 : ℕ) = (N : ℝ) ^ (-(13 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]; norm_num
    have hN20 : 0 ≤ (N : ℝ) ^ (-(20 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
    have hT4 : 54 * ((N : ℝ) ^ (-(20 : ℝ)) * ((N : ℝ) * (K * lScale N ^ σ) ^ 2 *
        (D0Long κ N ^ 2 * MLong β N * AStarLong β κ N * (tauLong β κ N + mLong β κ N)))) ≤
        pLong β κ N / 4 := by
      have b1 := mul_le_mul_of_nonneg_left hX hN20
      have b2 : (N : ℝ) ^ (-(20 : ℝ)) * (2 * (K * K) * (N : ℝ) ^ (7 : ℕ)) =
          2 * (K * K) * (N : ℝ) ^ (-(13 : ℝ)) := by rw [← hNpow]; ring
      rw [b2] at b1
      have b3 : 54 * (2 * (K * K) * (N : ℝ) ^ (-(13 : ℝ))) ≤ 1 / 4 := by linarith
      have b4 : (1 : ℝ) / 4 ≤ pLong β κ N / 4 := by linarith
      linarith
    linarith [hT1, hT2, hT3, hT4]

/-! ### The deterministic step -/

/-- **A configuration good in both variables is not exceptional** (rev3 L1256-1446; B.2.1 (c)):
if `S(Z̃) = Z` for `Z̃ = tl t Z`, `Z̃` satisfies `NewGood`, the cutoff is one near `t` along `Ψ`
when `t ∈ (0, T)`, `d` is dominated by `B, J` at `t`, and the scale inequalities hold, then `Z` is
not in `LogCorrectionBad` for `P = Pfull`, `Q = flowDerivCap`, `R = logR`.  At a non-regular point
`R = M ≥ |𝓡| + |Q|`; at a regular point `rcal_sub_flowDerivCap_eq` and
`abs_taylorRHS_sub_DP0Expand_le` give `|𝓡 - Q| ≤ CU p + Rlong + o(p) ≤ C A p + Rlong`, and
`R = min(Rlong, M)`. -/
theorem fixedCore_not_bad {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) {Cb cc c₁ σ : ℝ}
    (hCb : 0 < Cb) {tl : ℝ → Config N → Config N} (htl : e.IsShiftMap Cb cc c₁ T N tl)
    {𝒢fun : ℝ → Config N → Finset (Fin N)} (h𝒢 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood e N t Z σ (𝒢fun t Z))
    {Ψ : ℝ → Config N → Config N} (hΨ : IsParticleFlow Kε Ψ) {M₀ M : ℝ} (hM₀ : 0 ≤ M₀)
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N, |e.Rcal t Z| + M₀ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {Z : Config N} {K c' CU C c₁' A C₁ C₂ : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hSZ : e.orig N t (tl t Z) = Z)
    (hnear : t ∈ Ioo (0 : ℝ) T → e.CutoffNear Cb cc N Ψ t Z)
    (hG : e.NewGood N t (tl t Z) Cb σ K c' CU)
    (hdom : ∀ z z' : Phase, ‖e.dik N t z z'‖ ≤ e.Bik Cb N t z z' ∧
      ‖fderiv ℝ (fun v : Pos => e.dik N t (z.1, v) z') z.2‖ ≤ e.Jik Cb N t z z' ∧
      ‖fderiv ℝ (fun v : Pos => e.dik N t z (z'.1, v)) z'.2‖ ≤ e.Jik Cb N t z z')
    (hnumP : (2 * K + K * lScale N ^ σ * K) * lScale N ^ (-c') ≤ lScale N ^ (-c₁'))
    (hnumR : CU * pLong β κ N +
        (6 * K * lScale N ^ (-c') * pLong β κ N +
          K * lScale N ^ σ * pLong β κ N * (K * lScale N ^ σ * lScale N ^ (-c')) +
          54 * (pLong β κ N * lScale N ^ (-(κ / 4)) + (N : ℝ) ^ (-(20 : ℝ)) *
            ((N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long κ N ^ 2 * MLong β N *
              AStarLong β κ N * (tauLong β κ N + mLong β κ N))))) ≤ C * A * pLong β κ N) :
    Z ∉ e.CorrectionBad (e.Pfull N tl) (flowDerivCap Kε (e.Pfull N tl) M₀)
      (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ C c₁' A C₁ C₂ t := by
  rintro ⟨-, hbad⟩
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hp : 0 < pLong β κ N := fixedCore_pLong_pos β κ hN1
  have hm := fixedCore_mLong_nonneg β κ N
  have hε := fixedCore_cutoffScale_nonneg β N
  have hχ : IsCutoffProfile e.χ := by subst he; exact hD.profile
  have heβ : e.β = β := by subst he; rfl
  have heκ : e.κ = κ := by subst he; rfl
  rcases hbad with hP | hR
  · have h := e.abs_Pfull_le_of_newGood tl hCb.le (by rw [heβ, heκ]; exact hm)
      (by rw [heβ]; exact hε) hK rfl hSZ hG (fun i k => ⟨(hdom _ _).2.1, (hdom _ _).2.2⟩)
    rw [heβ, heκ] at h
    have h2 : (2 * K + K * lScale N ^ σ * K) * lScale N ^ (-c') * pLong β κ N ≤
        lScale N ^ (-c₁') * pLong β κ N := mul_le_mul_of_nonneg_right hnumP hp.le
    linarith
  · have hQ : |flowDerivCap Kε (e.Pfull N tl) M₀ t Z| ≤ M₀ := abs_flowDerivCap_le _ _ hM₀ t Z
    have hRQ : |e.Rcal t Z - flowDerivCap Kε (e.Pfull N tl) M₀ t Z| ≤ M := by
      have := hM t ht Z
      have := abs_sub (e.Rcal t Z) (flowDerivCap Kε (e.Pfull N tl) M₀ t Z)
      linarith
    have hCAp : 0 ≤ C * A * pLong β κ N := by positivity
    by_cases hreg : (t, Z) ∈ e.regSet Cb cc N T M₀ tl Ψ
    · have ht' : t ∈ Ioo (0 : ℝ) T := hreg.1
      obtain ⟨hres, hid⟩ := PairEnv.rcal_sub_flowDerivCap_eq hD hS e he htl hΨ hreg (hnear ht')
      have hU := PairEnv.pairwiseSum_UEps_split hD hS e he ht (tl t Z)
      have h3 := e.abs_taylorRHS_sub_DP0Expand_le hN1 hχ hCb.le hK hG hres (h𝒢 t ht (tl t Z))
        (fun i k => (hdom _ _).1) hU
      rw [← hid, heβ, heκ] at h3
      unfold PairEnv.logR at hR
      simp only [hreg, ↓reduceIte] at hR
      unfold PairEnv.RlongAt at hR
      rcases le_total (e.Rlong Cb N t (tl t Z) (fun i => e.eVelPath (shiftPath Ψ tl t Z) t i)
          (𝒢fun t (tl t Z))) M with hle | hle
      · rw [min_eq_left hle] at hR
        linarith
      · rw [min_eq_right hle] at hR
        linarith
    · unfold PairEnv.logR at hR
      simp only [hreg, ↓reduceIte] at hR
      linarith

/-! ### Assembly -/

/-- **The fixed-time clause of Proposition 5** (`eq:fixed`; B.2.1): the body of
`FixedTimeCoreStatement`.  Constants: `Cb` of `fixedCore_Cb`, `c₁₀, θ` of `fixedCore_origGood`,
`σ = min(σ₀ (B.3.7, B.3.9), σ₀ (B.3.10), c/8, 1/2)`, `C = 5 CU + 1`, `c₁' = c/4` with `c, CU` of
`fixedCore_newGood`.  For `t ∈ [0, T]`: the exceptional set is covered by the complement of the
good set `G` of the original variables (measure `≤ e^{-(A+1)p}`) and by
`S((S_new) ∩ ShiftImage)` with `S_new` the configurations of the new variables satisfying
`eq:occ` with `(C₁, K C₂)` where `NewGood` fails (measure `≤ e^{-(2A+3)p}`, hence
`≤ e^{p/2 - (2A+3)p/2} = e^{-(A+1)p}` after `transfer_through_change`); `2 e^{-(A+1)p} ≤ e^{-Ap}`. -/
theorem fixedCore_main :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ Cb : ℝ, 0 < Cb ∧ ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
    ∃ σ : ℝ, 0 < σ ∧ ∃ C c₁' : ℝ, 0 < c₁' ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ →
      ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
      ∀ 𝒢fun : ℝ → Config N → Finset (Fin N), (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood e N t Z σ (𝒢fun t Z)) →
      ∀ Ψ : ℝ → Config N → Config N, IsParticleFlow Kε Ψ →
      ∀ M₀ M : ℝ, 0 ≤ M₀ →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N, |e.Rcal t Z| + M₀ ≤ M) →
      ∀ t ∈ Icc (0 : ℝ) T,
        Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
            (e.CorrectionBad (e.Pfull N tl) (flowDerivCap Kε (e.Pfull N tl) M₀)
              (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ C c₁' A C₁ C₂ t) ≤
          ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Kocc, hKocc, HO⟩ := fixedCore_origGood
  obtain ⟨c₂, hc₂, HN⟩ := fixedCore_newGood ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cb, hCb, HΛ, Nd, Hd⟩ := fixedCore_Cb ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₁₀, θ, σ₀, hc₁₀, hθ, hσ₀, HO⟩ := HO ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨σT, hσT, HT⟩ := transfer_through_change ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀ Cb hCb
  refine ⟨Cb, hCb, c₁₀, θ, hc₁₀, hθ, fun c₁ hc₁ hc₁le cc hcc hccle => ?_⟩
  set σ : ℝ := min (min σ₀ σT) (min (c₂ / 8) (1 / 2)) with hσ_def
  have hσ : 0 < σ := lt_min (lt_min hσ₀ hσT) (lt_min (by positivity) (by norm_num))
  have hσσ₀ : σ ≤ σ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hσσT : σ ≤ σT := (min_le_left _ _).trans (min_le_right _ _)
  have hσc : σ ≤ c₂ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ1 : σ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨CU, hCU, HNσ⟩ := HN Cb hCb σ hσ (hσc.trans (by linarith))
  refine ⟨σ, hσ, 5 * CU + 1, c₂ / 4, by positivity, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CΛ, NΛ, HΛσ⟩ := HΛ σ hσ
  obtain ⟨c₀, hc₀, HOc⟩ := HO c₁ hc₁ hc₁le cc hcc hccle σ hσ hσσ₀ CΛ C₁ C₂ hC₁
  obtain ⟨Cσ, NO, HOA⟩ := HOc (A + 1) (by linarith)
  obtain ⟨K, hK, NN, HNA⟩ := HNσ (2 * A + 3) (by linarith) C₁ (Kocc * C₂) hC₁
  obtain ⟨NT, HTA⟩ := HT σ hσ hσσT Cσ CΛ c₀ C₁ C₂ hc₀ (2 * A + 3) (1 / 2) (by norm_num)
  obtain ⟨Nnum, Hnum⟩ := fixedCore_numerics hD.β_mem hD.κ_mem hσ hσc hσ1 hK
  refine ⟨max (max (max NΛ NO) (max NN NT)) (max Nd Nnum), ?_⟩
  intro f φ N Kε ob hS hN e he tl htl 𝒢fun h𝒢 Ψ hΨ M₀ M hM₀ hM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNΛ, hNO⟩, hNN, hNT⟩, hNd, hNnum⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hN2, hexp, hnumP, hnumE⟩ := Hnum N hNnum
  have hp : 0 < pLong β κ N := fixedCore_pLong_pos β κ (by omega)
  -- (a) the good set in the original variables
  obtain ⟨G, hGμ, hGZ⟩ := HOA f φ N Kε ob hS hNO e he tl htl t ht
  -- (b) the exceptional set in the new variables
  set Snew : Set (Config N) := {Zn | OccupationCondition β C₁ (Kocc * C₂) Zn ∧
    ¬ e.NewGood N t Zn Cb σ K c₂ (CU * (2 * A + 3))} with hSnew_def
  have hSμ := HNA f φ N Kε ob hS hNN e he t ht
  -- (d) the transfer
  have hΛt := HΛσ f φ hLS N hNΛ Kε hS.kernel t ht
  have hTr := HTA f φ hLS N hNT Kε hS.kernel t ht hΛt Snew (by subst he; exact hSμ)
  -- the covering
  have hcov : e.CorrectionBad (e.Pfull N tl) (flowDerivCap Kε (e.Pfull N tl) M₀)
      (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ (5 * CU + 1) (c₂ / 4) A C₁ C₂ t ⊆
      ({Z | OccupationCondition β C₁ C₂ Z} \ G) ∪
        shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t ''
          (Snew ∩ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N) := by
    intro Z hZ
    have hocc : OccupationCondition β C₁ C₂ Z := hZ.1
    by_cases hZG : Z ∈ G
    · right
      obtain ⟨hSZ, hIm, hocc', hnear⟩ := hGZ Z hZG hocc
      by_cases hNG : e.NewGood N t (tl t Z) Cb σ K c₂ (CU * (2 * A + 3))
      · exfalso
        have hdom : ∀ z z' : Phase, ‖e.dik N t z z'‖ ≤ e.Bik Cb N t z z' ∧
            ‖fderiv ℝ (fun v : Pos => e.dik N t (z.1, v) z') z.2‖ ≤ e.Jik Cb N t z z' ∧
            ‖fderiv ℝ (fun v : Pos => e.dik N t z (z'.1, v)) z'.2‖ ≤ e.Jik Cb N t z z' := by
          subst he
          exact Hd f φ hLS N hNd Kε hS.kernel t ht
        refine fixedCore_not_bad hD hS e he hCb htl h𝒢 hΨ hM₀ hM ht hK (by positivity)
          (by linarith) hSZ (fun h => hnear h Ψ hΨ) hNG hdom hnumP
          ?_ hZ
        have h1 : CU * (2 * A + 3) * pLong β κ N ≤ 5 * CU * A * pLong β κ N := by
          have : CU * (2 * A + 3) ≤ 5 * CU * A := by nlinarith
          exact mul_le_mul_of_nonneg_right this hp.le
        have h2 : pLong β κ N ≤ A * pLong β κ N := by nlinarith
        have h3 := hnumE
        linarith
      · refine ⟨tl t Z, ⟨⟨hocc', hNG⟩, ?_⟩, ?_⟩
        · subst he; exact hIm
        · subst he; exact hSZ
    · left
      exact ⟨hocc, hZG⟩
  -- the union bound
  have hA1 : Real.exp (1 / 2 * pLong β κ N - (2 * A + 3) * pLong β κ N / 2) =
      Real.exp (-((A + 1) * pLong β κ N)) := by
    congr 1; ring
  rw [hA1] at hTr
  have hfin : ENNReal.ofReal (Real.exp (-((A + 1) * pLong β κ N))) +
      ENNReal.ofReal (Real.exp (-((A + 1) * pLong β κ N))) ≤
      ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-((A + 1) * pLong β κ N)) =
        Real.exp (-(A * pLong β κ N)) * Real.exp (-pLong β κ N) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    have := Real.exp_pos (-(A * pLong β κ N))
    nlinarith
  calc _ ≤ Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
          (({Z | OccupationCondition β C₁ C₂ Z} \ G) ∪
            shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t ''
              (Snew ∩ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
                (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N)) :=
        measure_mono hcov
    _ ≤ _ := (measure_union_le _ _).trans ?_
    _ ≤ _ := hfin
  refine add_le_add hGμ ?_
  subst he
  exact hTr

end CoulombCutoff
