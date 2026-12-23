module

public import CoulombCutoff.Long.S4Pair.PairTotal
public import CoulombCutoff.Long.S4Pair.VisitLongAux

/-!
# rev3 §4.3: visits and the weight `V` (`eq:visit`, node B.4.6)

Realises `eq:visit` (rev3 L1186-1193): a visit to radius `r ≲ τ` during `[0, τ]` implies
`H ≳ min(1, r_0²/r²)/⟨u⟩` (integrate over a time `c max(r_0, r)/⟨u⟩` about the visit), and
`N ‖V‖_{row,1} ≼ N τ r_0² + 1/A_* ≲ 1` (= rev4 A.S4.8, L577-585).  Also `N τ r_0² = 1`
(`r_0 = (Nτ)^{-1/2}`) and `A_* ≥ 1`, the printed `≲ 1`.

Lean form: `PairDet`; the visit is `∃ s ∈ [0, τ], |R_s| ≤ r` with `ε ≤ r ≤ 4τ` and `u = v - v'`
(the paper's "`r ≲ τ`"; `H ≳` is `⟨u⟩⁻¹ min(1, r_0²/r²) ≤ C H`).
Differs from the paper: the visit radius is a fixed multiple (here 1) of `r`; the row norm is in
both orientations (symmetric kernel).

Main declarations: `VisitLongStatement`, `visit_long`, `Nτr0sq_eq_one`.
-/

@[expose] public section

namespace CoulombCutoff

open scoped ENNReal

/-- **`eq:visit`** (rev3 L1186-1193; B.4.6); see the module docstring. -/
def VisitLongStatement : Prop :=
  PairDet fun N σ C e t =>
    (∀ z z' : Phase, ∀ r : ℝ, cutoffScale e.β N ≤ r → r ≤ 4 * tauLong e.β e.κ N →
      (∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N), ‖e.ctx.relPos t s z z'‖ ≤ r) →
        min 1 (r0Long e.β e.κ N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤
          C * e.Hvis N t z z') ∧
    ENNReal.ofReal N * rowNormQ 1 (e.mu t) (e.Vvis N t) ≤
      ENNReal.ofReal (C * lScale N ^ σ *
        (N * tauLong e.β e.κ N * r0Long e.β e.κ N ^ 2 + (AStarLong e.β e.κ N)⁻¹))

/-- rev3 `eq:visit` (L1186-1193; B.4.6). Route: = rev4 A.S4.8. Lower bound: `visit_lower_generic`
(rev4 `visit_implies_H` with `visit_core`) for the §3 context `sctx` (same relative paths as
`ctx`, field `L`-Lipschitz by `vp_bounds_long`). Row bound: `PairEnv.lintegral_Vvis_le`
(transport `μ_t ↦ μ_{t+s}`, spatial means of `r₀²(r₀²+|y|²)^{-3/2}` and `(ε²+|y|²)^{-1}`),
`r₀^{-δ} ≤ L^σ` with `δ = min(1, σ/21)` (the paper's `log`-loss), `N τ r₀² = 1`. -/
theorem visit_long : VisitLongStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, henv⟩ := visit_env_facts hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  have hn := hD.datum.n_gt
  set δ : ℝ := min 1 (σ / 21) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδσ : 21 * δ ≤ σ := by have := min_le_right 1 (σ / 21); linarith
  set Mr : ℝ := K * ∫ v : Pos, angleBr v ^ (-n) with hMr
  have hMr0 : 0 ≤ Mr :=
    mul_nonneg hK0 (MeasureTheory.integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  set C₂ : ℝ := 2 * (Mr * (4 * Real.pi / δ) + 1) + 2 * (Mr * (4 * Real.pi) + 1) with hC₂
  set C : ℝ := max (432 * Real.exp 1) C₂ with hC
  obtain ⟨N₁, hN₁⟩ := two_tau_log_sq_le hβ.1 hκ.1 (δ := 1 / (64 * (L + 1))) (by positivity)
  refine ⟨C, max N₁ 3, ?_⟩
  intro f φ N Kε ob hS hN t ht
  obtain ⟨hsh, hgK, hprob⟩ := henv f φ N Kε ob hS
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog : 1 ≤ Real.log N ^ 2 := one_le_log_sq hN3
  obtain ⟨hNτr, hr₀τ, hA1, hr₀δ⟩ := visit_scale_facts hβ hκ hN1 hδ0.le hδσ
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos hL1
  have hτ0 : 0 < tauLong β κ N := Real.rpow_pos_of_pos hLpos _
  have hm0 : 0 < mLong β κ N := Real.rpow_pos_of_pos hLpos _
  have hA0 : 0 < AStarLong β κ N := lt_of_lt_of_le one_pos hA1
  have hr₀0 : 0 < r0Long β κ N := Real.rpow_pos_of_pos (mul_pos hNpos hτ0) _
  have hτlog := hN₁ N ((le_max_left _ _).trans hN)
  rw [le_div_iff₀ (by positivity)] at hτlog
  have hX1 : tauLong β κ N * Real.log N ^ 2 ≤ 1 := by
    have : 0 ≤ L * (2 * tauLong β κ N * Real.log N ^ 2) := by positivity
    nlinarith
  have hLτ : (L + 1) * tauLong β κ N ≤ 1 / 32 := by
    have : (L + 1) * tauLong β κ N ≤ (L + 1) * (tauLong β κ N * Real.log N ^ 2) := by
      have : tauLong β κ N ≤ tauLong β κ N * Real.log N ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    nlinarith
  have hτ1 : tauLong β κ N ≤ 1 := by nlinarith
  have hY1 : mLong β κ N * Real.log N ^ 2 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mLong_le_tauLong hβ hκ.1 hN1) (sq_nonneg _)) hX1
  have hσL : 1 ≤ lScale N ^ σ := Real.one_le_rpow hL1 hσ.le
  refine ⟨fun z z' r hεr hr4 hvis => ?_, ?_⟩
  · -- the lower bound on `H`
    have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hεr
    have hLip : ∀ σ' ∈ Set.Icc (0 : ℝ) (tauLong β κ N), ∀ x y : Pos,
        ‖selfField ω f (t + σ') x - selfField ω f (t + σ') y‖ ≤ L * ‖x - y‖ :=
      fun σ' hσ' x y => hsh.lip (t + σ') ⟨by linarith [ht.1, hσ'.1], by linarith [ht.2, hσ'.2]⟩ x y
    have hXτ : tauLong β κ N ≤ tauLong β κ N * Real.log N ^ 2 := by nlinarith
    have key := visit_lower_generic hsh.char hL0 hτ0 hLτ hLip hr0 hr4 hr₀0 hr₀τ hXτ z z' hvis
      _ rfl
    have ha : 0 < angleBr (z.2 - z'.2) := lt_of_lt_of_le one_pos (one_le_angleBr _)
    have hq : 0 ≤ min 1 (r0Long β κ N ^ 2 / r ^ 2) := le_min zero_le_one (by positivity)
    have hH0 : 0 ≤ PairEnv.Hvis ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z' :=
      le_trans (by positivity) key
    have hC1 : 432 * Real.exp 1 ≤ C := le_max_left _ _
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    calc min 1 (r0Long β κ N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2)
        = 432 * Real.exp 1 * (Real.exp (-1) / 432 * min 1 (r0Long β κ N ^ 2 / r ^ 2) /
            angleBr (z.2 - z'.2)) := by
          rw [show 432 * Real.exp 1 * (Real.exp (-1) / 432 * min 1 (r0Long β κ N ^ 2 / r ^ 2) /
            angleBr (z.2 - z'.2)) = (Real.exp 1 * Real.exp (-1)) *
              (min 1 (r0Long β κ N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2)) by ring, he, one_mul]
      _ ≤ 432 * Real.exp 1 * PairEnv.Hvis ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
            N t z z' := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ C * PairEnv.Hvis ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z' :=
          mul_le_mul_of_nonneg_right hC1 hH0
  · -- the row bound
    set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
    have hrow := rowNormQ_one_le_of_symm (μ := e.mu t) (F := e.Vvis N t)
      (fun z z' => e.Vvis_nonneg hN1 t z z') (e.visitAux_Vvis_comm N t)
      (fun z => e.continuous_Vvis hsh hN1 t z)
      (fun z => e.lintegral_Vvis_le hn hK0 hsh (initialReference ϕ Cg W fin N) (fun _ _ => rfl)
        hgK hprob hN1 ht hδ0 (by linarith) hX1 hY1 z)
    refine (mul_le_mul_of_nonneg_left hrow (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul hNpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    set τ := tauLong β κ N with hτ
    set m := mLong β κ N with hm
    set r₀ := r0Long β κ N with hr₀
    set A := AStarLong β κ N with hA
    set Λ := lScale N ^ σ with hΛ
    have hx : r₀ ^ (-δ) ≤ Λ := hr₀δ
    have e1 : (N : ℝ) * (2 * τ * (Mr * (r₀ ^ 2 * r₀ ^ (-δ) * (4 * Real.pi / δ)) + r₀ ^ 2) +
        ((N : ℝ) * m * A)⁻¹ * (2 * m * (Mr * (4 * Real.pi) + 1))) =
        2 * ((N : ℝ) * τ * r₀ ^ 2) * (Mr * r₀ ^ (-δ) * (4 * Real.pi / δ) + 1) +
          2 * (Mr * (4 * Real.pi) + 1) * A⁻¹ := by
      field_simp
    rw [e1, hNτr]
    have hAinv : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1
    have hAinv0 : 0 ≤ A⁻¹ := inv_nonneg.2 hA0.le
    have hpi : 0 ≤ 4 * Real.pi / δ := by positivity
    have h1 : Mr * r₀ ^ (-δ) * (4 * Real.pi / δ) ≤ Mr * Λ * (4 * Real.pi / δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hMr0) hpi
    have h2 : 2 * (Mr * (4 * Real.pi) + 1) * A⁻¹ ≤ 2 * (Mr * (4 * Real.pi) + 1) * Λ := by
      have : 0 ≤ 2 * (Mr * (4 * Real.pi) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left (hAinv.trans hσL) this
    have h3 : 2 * 1 * (Mr * Λ * (4 * Real.pi / δ) + 1) ≤ 2 * (Mr * (4 * Real.pi / δ) + 1) * Λ := by
      have : 0 ≤ Mr * (4 * Real.pi / δ) := by positivity
      nlinarith
    have hC2 : C₂ ≤ C := le_max_right _ _
    have hC₂0 : 0 ≤ C₂ := by positivity
    calc 2 * 1 * (Mr * r₀ ^ (-δ) * (4 * Real.pi / δ) + 1) + 2 * (Mr * (4 * Real.pi) + 1) * A⁻¹
        ≤ 2 * 1 * (Mr * Λ * (4 * Real.pi / δ) + 1) + 2 * (Mr * (4 * Real.pi) + 1) * Λ := by
          linarith
      _ ≤ C₂ * Λ := by
          have hC₂Λ : C₂ * Λ = 2 * (Mr * (4 * Real.pi / δ) + 1) * Λ +
              2 * (Mr * (4 * Real.pi) + 1) * Λ := by rw [hC₂]; ring
          linarith [h3]
      _ ≤ C * Λ := mul_le_mul_of_nonneg_right hC2 (by linarith)
      _ = C * Λ * 1 := (mul_one _).symm
      _ ≤ C * Λ * (1 + A⁻¹) := by
          have hC0 : 0 ≤ C := le_trans hC₂0 hC2
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 (by linarith))

/-- `N τ r_0² = 1` and `A_* ≥ 1` (so `N τ r_0² + 1/A_* ≲ 1`, L1193). -/
theorem Nτr0sq_eq_one (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) (hκ : 0 < κ) :
    (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 = 1 ∧ 1 ≤ AStarLong β κ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hL1 : 1 ≤ lScale N := by
    unfold lScale
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos hL1
  refine ⟨?_, ?_⟩
  · have h0 : 0 < (N : ℝ) * tauLong β κ N :=
      mul_pos hNpos (Real.rpow_pos_of_pos hLpos _)
    unfold r0Long
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
    exact Real.rpow_neg_one _ ▸ mul_inv_cancel₀ h0.ne'
  · unfold AStarLong
    exact Real.one_le_rpow hL1 (by positivity)

end CoulombCutoff
